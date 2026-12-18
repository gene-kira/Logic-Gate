import os
import multiprocessing

# 1. Detect all physical/logical CPU cores before importing TensorFlow
TOTAL_CORES = multiprocessing.cpu_count()
PHYSICAL_CORES = max(1, TOTAL_CORES // 2)

# Configure OpenMP & Intel/AMD MKL thread pools to saturate all cores at base clock
os.environ["OMP_NUM_THREADS"] = str(TOTAL_CORES)
os.environ["TF_NUM_INTRAOP_THREADS"] = str(PHYSICAL_CORES)
os.environ["TF_NUM_INTEROP_THREADS"] = str(PHYSICAL_CORES)
os.environ["KMP_BLOCKTIME"] = "0"
os.environ["KMP_AFFINITY"] = "granularity=fine,compact,1,0"

import numpy as np
import tensorflow as tf
from tensorflow.keras import layers, models, optimizers, callbacks
import optuna

# Apply thread configuration directly to TensorFlow runtime
tf.config.threading.set_intra_op_parallelism_threads(PHYSICAL_CORES)
tf.config.threading.set_inter_op_parallelism_threads(PHYSICAL_CORES)


# 2. Fixed ResNet Block with 1x1x1 projection shortcut when filter dimensions change
def resnet_block(x, filters, kernel_size=3, stride=1, dropout_rate=0.2):
    shortcut = x
    in_channels = x.shape[-1]

    if stride != 1 or in_channels != filters:
        shortcut = layers.Conv3D(
            filters=filters,
            kernel_size=(1, 1, 1),
            strides=stride,
            padding="same"
        )(shortcut)
        shortcut = layers.BatchNormalization()(shortcut)

    x = layers.Conv3D(
        filters=filters,
        kernel_size=(kernel_size, kernel_size, kernel_size),
        strides=stride,
        padding="same"
    )(x)
    x = layers.BatchNormalization()(x)
    x = layers.Activation("relu")(x)

    if dropout_rate > 0:
        x = layers.Dropout(dropout_rate)(x)

    x = layers.Conv3D(
        filters=filters,
        kernel_size=(kernel_size, kernel_size, kernel_size),
        strides=1,
        padding="same"
    )(x)
    x = layers.BatchNormalization()(x)

    x = layers.Add()([shortcut, x])
    return layers.Activation("relu")(x)


# 3. Temporal ResNet Architecture
def build_temporal_resnet(input_shape, num_classes=10, dropout_rate=0.2):
    inputs = layers.Input(shape=input_shape)

    # Temporal fusion stem: (seq_length, height, width, channels)
    x = layers.Conv3D(filters=32, kernel_size=(3, 3, 3), padding="same", activation="relu")(inputs)
    x = layers.MaxPooling3D(pool_size=(1, 2, 2))(x)

    for i in range(4):
        stride = (1, 2, 2) if i > 0 else 1
        x = resnet_block(x, filters=64 * (2 ** i), stride=stride, dropout_rate=dropout_rate)

    x = layers.GlobalAveragePooling3D()(x)
    # Output raw logits (float32 for numerical stability)
    outputs = layers.Dense(num_classes, dtype="float32")(x)

    return models.Model(inputs=inputs, outputs=outputs)


# 4. Multi-Core Parallel Data Pipeline (Replaces 4D-only ImageDataGenerator)
def augment_sequence(seq, label):
    # Applies fast vectorized augmentations across all frames in parallel on CPU cores
    seq = tf.image.random_flip_left_right(seq)
    seq = tf.image.random_brightness(seq, max_delta=0.15)
    seq = tf.image.random_contrast(seq, lower=0.85, upper=1.15)
    return seq, label


def build_parallel_dataset(X, y, batch_size=32, is_training=True):
    dataset = tf.data.Dataset.from_tensor_slices((X, y))

    if is_training:
        dataset = dataset.shuffle(buffer_size=len(X))
        # Spread augmentation across ALL available CPU cores simultaneously
        dataset = dataset.map(
            augment_sequence,
            num_parallel_calls=tf.data.AUTOTUNE,
            deterministic=False
        )

    dataset = dataset.batch(batch_size, drop_remainder=is_training)
    # Prefetch keeps all cores fed with zero idle wait time
    dataset = dataset.prefetch(buffer_size=tf.data.AUTOTUNE)
    return dataset


# 5. Load Temporal Data (Formatted as: samples, seq_length, height, width, channels)
def load_temporal_data(num_samples=400, seq_length=5, height=112, width=112, channels=3):
    X_seq = np.random.rand(num_samples, seq_length, height, width, channels).astype(np.float32)
    y_seq = np.random.randint(0, 10, size=(num_samples,)).astype(np.int32)
    return X_seq, y_seq


# 6. Optuna Objective Function
def objective(trial, train_ds, val_ds, input_shape):
    learning_rate = trial.suggest_float("learning_rate", 1e-5, 1e-3, log=True)
    dropout_rate = trial.suggest_float("dropout_rate", 0.0, 0.5)

    model = build_temporal_resnet(input_shape=input_shape, num_classes=10, dropout_rate=dropout_rate)

    # Built-in Keras AdamW replaces deprecated tensorflow_addons
    optimizer = optimizers.AdamW(learning_rate=learning_rate, weight_decay=1e-4)
    loss_fn = tf.keras.losses.SparseCategoricalCrossentropy(from_logits=True)

    model.compile(optimizer=optimizer, loss=loss_fn, metrics=["accuracy"])

    early_stopping = callbacks.EarlyStopping(monitor="val_loss", patience=3, restore_best_weights=True)

    history = model.fit(
        train_ds,
        epochs=10,
        validation_data=val_ds,
        callbacks=[early_stopping],
        verbose=1
    )

    return max(history.history["val_accuracy"])


# 7. Main Execution
def main():
    print(f"[BEAST MODE] Active across {TOTAL_CORES} logical threads ({PHYSICAL_CORES} physical cores)")

    input_shape = (5, 112, 112, 3)  # (seq_length, height, width, channels)
    X_train, y_train = load_temporal_data(num_samples=320)
    X_val, y_val = load_temporal_data(num_samples=80)

    train_ds = build_parallel_dataset(X_train, y_train, batch_size=32, is_training=True)
    val_ds = build_parallel_dataset(X_val, y_val, batch_size=32, is_training=False)

    # Maximize validation accuracy
    study = optuna.create_study(
        direction="maximize",
        sampler=optuna.samplers.TPESampler(),
        pruner=optuna.pruners.MedianPruner()
    )
    study.optimize(lambda trial: objective(trial, train_ds, val_ds, input_shape), n_trials=5)

    best_trial = study.best_trial
    print(f"\nBest Validation Accuracy: {best_trial.value:.4f}")
    print(f"Best Params: {best_trial.params}")

    # Train final model with optimal hyperparameters
    final_model = build_temporal_resnet(
        input_shape=input_shape,
        num_classes=10,
        dropout_rate=best_trial.params["dropout_rate"]
    )
    final_optimizer = optimizers.AdamW(
        learning_rate=best_trial.params["learning_rate"],
        weight_decay=1e-4
    )
    final_model.compile(
        optimizer=final_optimizer,
        loss=tf.keras.losses.SparseCategoricalCrossentropy(from_logits=True),
        metrics=["accuracy"]
    )

    checkpoint = callbacks.ModelCheckpoint("best_model_final.keras", monitor="val_loss", save_best_only=True)
    early_stopping = callbacks.EarlyStopping(monitor="val_loss", patience=5, restore_best_weights=True)

    final_model.fit(
        train_ds,
        epochs=25,
        validation_data=val_ds,
        callbacks=[checkpoint, early_stopping],
        verbose=1
    )

    # Export quantized TFLite model for ultra-fast multi-core CPU inference
    converter = tf.lite.TFLiteConverter.from_keras_model(final_model)
    converter.optimizations = [tf.lite.Optimize.DEFAULT]
    quantized_tflite_model = converter.convert()

    with open("optimized_beast_model.tflite", "wb") as f:
        f.write(quantized_tflite_model)

    print("Saved multi-core optimized model to optimized_beast_model.tflite")


if __name__ == "__main__":
    main()