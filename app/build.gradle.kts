import java.util.Properties

// Dec 7, 2026 — audit fix pass (B1/B2/B3): AGP 9.5.3, Kotlin 2.5.0,
// KSP 2.3.15, Room 2.8.5, compileSdk/targetSdk 36. This file was
// rewritten in that pass; every change is flagged NEEDS-CI-VERIFICATION
// in hidden_files/fix-log-parts/build-2026-12-07.md — no local build
// could run (sandbox blocks Gradle), so CI is the verification path.
// If CI goes red on this file, the documented fallback is AGP 8.13.2
// (last 8.x, supports compileSdk 36.1) + Gradle 8.13 + Kotlin 2.4.21.

plugins {
    alias(libs.plugins.android.application)
    alias(libs.plugins.kotlin.compose)
    alias(libs.plugins.ksp)
}

// Release-key properties (B1). local.properties is git-ignored and
// machine-specific; a missing file simply means "no release key here".
// NEVER put a password or key value in this file or in the repo.
val localProperties = Properties().apply {
    val f = rootProject.file("local.properties")
    if (f.exists()) f.inputStream().use { load(it) }
}
val releaseStoreFile: String? =
    localProperties.getProperty("release.store.file")
        ?: System.getenv("RELEASE_STORE_FILE")
val releaseStorePassword: String? =
    localProperties.getProperty("release.store.password")
        ?: System.getenv("RELEASE_STORE_PASSWORD")
val releaseKeyAlias: String? =
    localProperties.getProperty("release.key.alias")
        ?: System.getenv("RELEASE_KEY_ALIAS")
val releaseKeyPassword: String? =
    localProperties.getProperty("release.key.password")
        ?: System.getenv("RELEASE_KEY_PASSWORD")

android {
    namespace = "com.voidscry.app"
    compileSdk = 36
    // NDK r27 pin KEPT from the 0.4.51 tree (AGP 9.5 defaults to r28c;
    // CI installs r27). NEEDS-CI-VERIFICATION: if AGP 9.5 refuses r27,
    // move the pin (and CI setup-ndk) to r28 in the same pass.
    ndkVersion = "27.0.12077973"

    // G3.10 fix: AGP does not generate BuildConfig unless asked.
    // The Watch card's "Moat build" line reads VERSION_NAME from
    // it, so without this the 0.4.10 build fails to compile with
    // "Unresolved reference 'BuildConfig'" (Build #69).
    buildFeatures {
        buildConfig = true
    }

    defaultConfig {
        applicationId = "com.voidscry.app"
        minSdk = 26
        targetSdk = 36
        versionCode = 62
        versionName = "0.4.59"

        // b8 (audit, Dec 9 2026 follow-up): the dead
        // testInstrumentationRunner line is REMOVED — there is no
        // src/androidTest/ and no androidx.test dependency, so the
        // runner was never used. If an androidTest set ever lands
        // (audit b8 remaining work), re-add the runner WITH the
        // androidx.test:runner dependency; the runner alone does
        // nothing without it.
        ndk {
            abiFilters += "arm64-v8a"
        }
        externalNativeBuild {
            cmake {
                cppFlags += "-std=c++17"
                arguments += "-DANDROID_STL=c++_shared"
            }
        }
    }

    externalNativeBuild {
        cmake {
            path = file("src/main/cpp/CMakeLists.txt")
            version = "3.22.1"
        }
    }

    // RELEASE SIGNING (Dec 7, 2026 — audit B1 fix). The shipped APKs
    // were debug builds signed with a key whose private half was
    // committed in this repo (voidscry-debug-key.pem, password
    // "android") — that key is now removed from the tree (see
    // RELEASE_KEY_SETUP.md). The release key is created ONCE by
    // Cheri, kept OUT of the repo and OUT of Drive, and pointed at
    // here via local.properties or environment. If none of the four
    // values is present, no "release" signing config is created and
    // assembleRelease produces an UNSIGNED APK: build-only
    // verification, never to ship unsigned.
    //
    // DEBUG SIGNING (same pass): the old stable-debug-key machinery
    // (generateDebugKeystore task + debug signingConfig override +
    // committed PEMs) is GONE. Debug builds now use AGP's default
    // per-machine debug keystore. Consequence, stated plainly: the
    // next APK — debug or release — carries a NEW signature and will
    // NOT install over the 0.4.50 on her phone; that one install is
    // a fresh install (model re-download + sealed store reset). The
    // same is true of any future release key: the price of fixing B1
    // is one fresh install, and she must be told BEFORE she taps
    // install. If update-over-install for debug builds matters
    // again, put a NEW debug key in CI secrets (never the repo) and
    // wire it the same way as the release key below — see
    // RELEASE_KEY_SETUP.md.
    signingConfigs {
        if (releaseStoreFile != null && releaseStorePassword != null &&
            releaseKeyAlias != null && releaseKeyPassword != null
        ) {
            create("release") {
                storeFile = file(releaseStoreFile)
                storePassword = releaseStorePassword
                keyAlias = releaseKeyAlias
                keyPassword = releaseKeyPassword
            }
        }
    }

    buildTypes {
        release {
            // B2: R8 ON with real rules (proguard-rules.pro). First
            // R8 build — needs an on-device install + smoke test
            // before it ships to holders; CI green does not prove
            // the release APK runs.
            isMinifyEnabled = true
            // B1: the shipped APK must never be debuggable again.
            isDebuggable = false
            proguardFiles(
                getDefaultProguardFile("proguard-android-optimize.txt"),
                "proguard-rules.pro"
            )
            signingConfigs.findByName("release")?.let { signingConfig = it }
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
    buildFeatures {
        compose = true
    }
}

// B3: kotlinOptions.jvmTarget is deprecated in KGP 2.x — compilerOptions
// is the supported form (KGP 2.0+).
kotlin {
    compilerOptions {
        jvmTarget.set(org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17)
    }
}

// The APK ships under the product name, not the Gradle default
// (app-debug.apk) — Cheri's call, Oct 21, 2026.
// b3 fix (Dec 7, 2026): the old cast to the internal
// BaseVariantOutputImpl is gone — public Variant API instead, which
// works on AGP 8.5.2 and 9.x alike.
androidComponents {
    onVariants(selector().all()) { variant ->
        variant.outputs.forEach { output ->
            output.outputFileName.set("Void-Scry.apk")
        }
    }
}

dependencies {
    implementation(libs.androidx.core.ktx)
    implementation(libs.androidx.lifecycle.runtime.ktx)
    implementation(libs.androidx.activity.compose)
    implementation(platform(libs.androidx.compose.bom))
    implementation(libs.androidx.compose.ui)
    implementation(libs.androidx.compose.ui.tooling.preview)
    implementation(libs.androidx.compose.material3)
    implementation(libs.androidx.compose.material.icons.core)
    implementation(libs.androidx.navigation.compose)
    implementation(libs.androidx.lifecycle.viewmodel.compose)
    implementation(libs.androidx.lifecycle.process)
    implementation(libs.androidx.room.runtime)
    implementation(libs.androidx.room.ktx)
    implementation(libs.kotlinx.coroutines.android)
    implementation(libs.androidx.datastore.preferences)
    implementation(libs.androidx.work.runtime.ktx)
    // B5 (audit, migrated Dec 9 2026 follow-up): sqlcipher-android
    // 4.21.0, SupportOpenHelperFactory + explicit loadLibrary in
    // VoidScryDatabase. The new artifact's native libs ship
    // 16 KB-page aligned (closes the libsqlcipher half of B6 —
    // re-verify with readelf on the migration build).
    implementation(libs.sqlcipher.android)
    // B4 (audit): security-crypto 1.1.0-alpha06 is abandoned (stable
    // 1.1.0 has all APIs deprecated, no successor). The migration off
    // it (Tink-direct master key + Tink-encrypted passphrase store)
    // is proposed in the fix log, NOT applied here.
    implementation(libs.androidx.security.crypto)
    implementation(libs.tink.android)
    ksp(libs.androidx.room.compiler)
    testImplementation(libs.junit)
}
