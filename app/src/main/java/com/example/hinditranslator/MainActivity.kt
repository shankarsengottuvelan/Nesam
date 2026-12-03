package com.example.hinditranslator

import android.Manifest
import android.annotation.SuppressLint
import android.content.pm.PackageManager
import android.media.AudioAttributes
import android.media.AudioDeviceInfo
import android.media.AudioFormat
import android.media.AudioManager
import android.media.AudioRecord
import android.media.MediaPlayer
import android.media.MediaRecorder
import android.media.audiofx.AcousticEchoCanceler
import android.os.Build
import android.os.Bundle
import android.os.SystemClock
import android.speech.tts.TextToSpeech
import android.speech.tts.UtteranceProgressListener
import android.util.Base64
import android.view.View
import android.view.WindowManager
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.Button
import android.widget.EditText
import android.widget.ScrollView
import android.widget.Spinner
import android.widget.TextView
import androidx.appcompat.app.AppCompatActivity
import androidx.appcompat.widget.SwitchCompat
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
import com.google.android.gms.tasks.Tasks
import com.google.mlkit.common.model.DownloadConditions
import com.google.mlkit.nl.translate.TranslateLanguage
import com.google.mlkit.nl.translate.Translation
import com.google.mlkit.nl.translate.Translator
import com.google.mlkit.nl.translate.TranslatorOptions
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayOutputStream
import java.io.File
import java.net.HttpURLConnection
import java.net.URL
import java.security.MessageDigest
import java.util.Locale
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import kotlin.math.max
import kotlin.math.sqrt

class MainActivity : AppCompatActivity() {

    private enum class Direction { THEM_TO_ME, ME_TO_THEM }
    private data class Lang(val name: String, val mlKit: String, val tts: Locale, val stt: String)

    private val languages: Map<String, Lang> = listOf(
        Lang("Hindi", TranslateLanguage.HINDI, Locale("hi", "IN"), "hi-IN"),
        Lang("English", TranslateLanguage.ENGLISH, Locale.ENGLISH, "en-US"),
        Lang("Tamil", TranslateLanguage.TAMIL, Locale("ta", "IN"), "ta-IN"),
        Lang("Telugu", TranslateLanguage.TELUGU, Locale("te", "IN"), "te-IN"),
        Lang("Kannada", TranslateLanguage.KANNADA, Locale("kn", "IN"), "kn-IN"),
        Lang("Marathi", TranslateLanguage.MARATHI, Locale("mr", "IN"), "mr-IN"),
        Lang("Bengali", TranslateLanguage.BENGALI, Locale("bn", "IN"), "bn-IN"),
        Lang("Gujarati", TranslateLanguage.GUJARATI, Locale("gu", "IN"), "gu-IN"),
        Lang("Urdu", TranslateLanguage.URDU, Locale("ur", "IN"), "ur-IN"),
        Lang("Spanish", TranslateLanguage.SPANISH, Locale("es", "ES"), "es-ES"),
        Lang("French", TranslateLanguage.FRENCH, Locale.FRENCH, "fr-FR"),
        Lang("German", TranslateLanguage.GERMAN, Locale.GERMAN, "de-DE"),
        Lang("Italian", TranslateLanguage.ITALIAN, Locale.ITALIAN, "it-IT"),
        Lang("Portuguese", TranslateLanguage.PORTUGUESE, Locale("pt", "BR"), "pt-BR"),
        Lang("Dutch", TranslateLanguage.DUTCH, Locale("nl", "NL"), "nl-NL"),
        Lang("Russian", TranslateLanguage.RUSSIAN, Locale("ru", "RU"), "ru-RU"),
        Lang("Turkish", TranslateLanguage.TURKISH, Locale("tr", "TR"), "tr-TR"),
        Lang("Arabic", TranslateLanguage.ARABIC, Locale("ar"), "ar-SA"),
        Lang("Chinese", TranslateLanguage.CHINESE, Locale.CHINESE, "cmn-Hans-CN"),
        Lang("Japanese", TranslateLanguage.JAPANESE, Locale.JAPANESE, "ja-JP"),
        Lang("Korean", TranslateLanguage.KOREAN, Locale.KOREAN, "ko-KR"),
        Lang("Indonesian", TranslateLanguage.INDONESIAN, Locale("id", "ID"), "id-ID"),
        Lang("Vietnamese", TranslateLanguage.VIETNAMESE, Locale("vi", "VN"), "vi-VN"),
        Lang("Thai", TranslateLanguage.THAI, Locale("th", "TH"), "th-TH")
    ).associateBy { it.name }

    private val intervalLabels = listOf("Every 0.5 s (fastest, most API use)", "Every 1 s (balanced)", "Every 2 s (cheapest)")
    private val intervalFramesList = listOf(25, 50, 100)
    private val modes = listOf("Auto: both ways", "Them → me only", "Me → them only")

    // UI
    private lateinit var keyInput: EditText
    private lateinit var startBtn: Button
    private lateinit var statusText: TextView
    private lateinit var logText: TextView
    private lateinit var scroll: ScrollView
    private lateinit var langSpinner: Spinner
    private lateinit var theirSpinner: Spinner
    private lateinit var modeSpinner: Spinner
    private lateinit var fasterSwitch: SwitchCompat
    private lateinit var intervalSpinner: Spinner
    private lateinit var liveText: TextView

    // State shared with background threads
    @Volatile private var running = false
    @Volatile private var apiKey = ""
    @Volatile private var myLang: Lang = languages.getValue("English")
    @Volatile private var theirLang: Lang = languages.getValue("Hindi")
    private var pairKey = ""
    @Volatile private var modeIndex = 0
    @Volatile private var fasterMode = false
    @Volatile private var intervalFrames = 50       // 20 ms per frame: 25 = 0.5 s, 50 = 1 s, 100 = 2 s
    @Volatile private var segId = 0                 // changes whenever a sentence starts or ends
    private val interimBusy = AtomicBoolean(false)
    private val interimExecutor = Executors.newSingleThreadExecutor()
    @Volatile private var toMeReady = false
    @Volatile private var toThemReady = false
    private var toMe: Translator? = null
    private var toThem: Translator? = null
    private var tts: TextToSpeech? = null
    private var captureThread: Thread? = null
    private val executor = Executors.newSingleThreadExecutor()

    // Echo gate: mic audio is ignored while sound that could reach the mic is playing
    private val gateCount = AtomicInteger(0)
    private val gateIds = ConcurrentHashMap.newKeySet<String>()
    @Volatile private var gateUntil = 0L
    private val synthFiles = ConcurrentHashMap<String, File>()

    companion object {
        const val SAMPLE_RATE = 16000
        const val FRAME = 320                 // 20 ms
        const val SILENCE_FRAMES_TO_END = 30  // 600 ms of silence ends a sentence
        const val MIN_SPEECH_FRAMES = 12      // ignore blips shorter than ~240 ms
        const val MAX_SEGMENT_BYTES = SAMPLE_RATE * 2 * 10  // force-split after 10 s
        const val PREROLL_FRAMES = 15
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setContentView(R.layout.activity_main)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        keyInput = findViewById(R.id.keyInput)
        startBtn = findViewById(R.id.startBtn)
        statusText = findViewById(R.id.statusText)
        logText = findViewById(R.id.logText)
        scroll = findViewById(R.id.scroll)
        langSpinner = findViewById(R.id.langSpinner)
        modeSpinner = findViewById(R.id.modeSpinner)
        fasterSwitch = findViewById(R.id.fasterSwitch)
        liveText = findViewById(R.id.liveText)
        fasterSwitch.isChecked = prefsFaster()
        fasterMode = fasterSwitch.isChecked
        intervalSpinner = findViewById(R.id.intervalSpinner)
        intervalSpinner.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, intervalLabels)
        val savedInterval = getSharedPreferences("settings", MODE_PRIVATE).getInt("intervalIdx", 1)
        intervalSpinner.setSelection(savedInterval)
        intervalFrames = intervalFramesList[savedInterval]
        intervalSpinner.isEnabled = fasterSwitch.isChecked
        intervalSpinner.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(p: AdapterView<*>?, v: View?, pos: Int, id: Long) {
                intervalFrames = intervalFramesList[pos]
                getSharedPreferences("settings", MODE_PRIVATE).edit().putInt("intervalIdx", pos).apply()
            }
            override fun onNothingSelected(p: AdapterView<*>?) {}
        }
        fasterSwitch.setOnCheckedChangeListener { _, on ->
            fasterMode = on
            intervalSpinner.isEnabled = on
            getSharedPreferences("settings", MODE_PRIVATE).edit().putBoolean("faster", on).apply()
            if (!on) liveText.text = ""
        }

        val prefs = getSharedPreferences("settings", MODE_PRIVATE)
        keyInput.setText(prefs.getString("apiKey", ""))

        val names = languages.keys.toList()
        theirSpinner = findViewById(R.id.theirSpinner)
        theirSpinner.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, names)
        langSpinner.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, names)
        theirSpinner.setSelection(names.indexOf(prefs.getString("their", "Hindi")).coerceAtLeast(0))
        langSpinner.setSelection(names.indexOf(prefs.getString("mine", "English")).coerceAtLeast(0))
        val langListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(p: AdapterView<*>?, v: View?, pos: Int, id: Long) {
                theirLang = languages.getValue(names[theirSpinner.selectedItemPosition])
                myLang = languages.getValue(names[langSpinner.selectedItemPosition])
                prefs.edit().putString("their", theirLang.name).putString("mine", myLang.name).apply()
                setupTranslators()
            }
            override fun onNothingSelected(p: AdapterView<*>?) {}
        }
        theirSpinner.onItemSelectedListener = langListener
        langSpinner.onItemSelectedListener = langListener

        findViewById<Button>(R.id.swapBtn).setOnClickListener {
            if (running) { status("Stop first, then swap the languages."); return@setOnClickListener }
            val t = theirSpinner.selectedItemPosition
            theirSpinner.setSelection(langSpinner.selectedItemPosition)
            langSpinner.setSelection(t)
        }
        modeSpinner.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, modes)
        modeSpinner.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(p: AdapterView<*>?, v: View?, pos: Int, id: Long) { modeIndex = pos }
            override fun onNothingSelected(p: AdapterView<*>?) {}
        }

        tts = TextToSpeech(this) { status ->
            if (status == TextToSpeech.SUCCESS) {
                tts?.setOnUtteranceProgressListener(object : UtteranceProgressListener() {
                    override fun onStart(id: String?) {}
                    override fun onDone(id: String?) {
                        id ?: return
                        val f = synthFiles.remove(id)
                        if (f != null) runOnUiThread { playOnSpeaker(f, id) } else ungate(id)
                    }
                    @Deprecated("Deprecated in Java")
                    override fun onError(id: String?) { finishFailed(id) }
                    override fun onStop(id: String?, interrupted: Boolean) { finishFailed(id) }
                })
            }
        }

        startBtn.setOnClickListener { if (running) stopSession() else requestStart() }
    }

    private fun prefsFaster() = getSharedPreferences("settings", MODE_PRIVATE).getBoolean("faster", false)

    // ---------- Translators (on-device, ML Kit) ----------

    private fun setupTranslators() {
        val their = theirLang
        val mine = myLang
        if (their.name == mine.name) {
            toMeReady = false; toThemReady = false
            status("Choose two different languages.")
            return
        }
        val key = "${their.name}>${mine.name}"
        if (key == pairKey && toMe != null) return      // nothing changed
        pairKey = key

        toMe?.close(); toThem?.close()
        toMeReady = false; toThemReady = false

        val a = Translation.getClient(TranslatorOptions.Builder()
            .setSourceLanguage(their.mlKit).setTargetLanguage(mine.mlKit).build())
        val b = Translation.getClient(TranslatorOptions.Builder()
            .setSourceLanguage(mine.mlKit).setTargetLanguage(their.mlKit).build())
        toMe = a; toThem = b

        status("Downloading ${their.name} ⇄ ${mine.name} language packs (first time only)…")
        val cond = DownloadConditions.Builder().build()
        a.downloadModelIfNeeded(cond)
            .addOnSuccessListener { if (toMe === a) { toMeReady = true; checkReady() } }
            .addOnFailureListener { status("Language pack download failed. Check internet and reselect the language."); pairKey = "" }
        b.downloadModelIfNeeded(cond)
            .addOnSuccessListener { if (toThem === b) { toThemReady = true; checkReady() } }
            .addOnFailureListener { status("Language pack download failed. Check internet and reselect the language."); pairKey = "" }
    }

    private fun checkReady() { if (toMeReady && toThemReady) status("Ready") }

    // ---------- Start / stop ----------

    private fun requestStart() {
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO)
            != PackageManager.PERMISSION_GRANTED) {
            ActivityCompat.requestPermissions(this, arrayOf(Manifest.permission.RECORD_AUDIO), 1)
        } else startSession()
    }

    override fun onRequestPermissionsResult(code: Int, perms: Array<out String>, results: IntArray) {
        super.onRequestPermissionsResult(code, perms, results)
        if (code == 1 && results.firstOrNull() == PackageManager.PERMISSION_GRANTED) startSession()
        else status("Microphone permission is required.")
    }

    private fun startSession() {
        val key = keyInput.text.toString().trim()
        if (key.isEmpty()) { status("Paste your Google Cloud API key first."); return }
        if (theirLang.name == myLang.name) { status("Choose two different languages."); return }
        if (!(toMeReady && toThemReady)) { status("Language packs are still downloading…"); return }
        getSharedPreferences("settings", MODE_PRIVATE).edit().putString("apiKey", key).apply()
        apiKey = key

        gateCount.set(0); gateIds.clear(); gateUntil = 0L
        running = true
        startBtn.text = "Stop"
        status(if (earphonesConnected()) "Listening… (earphones detected: mic stays on while you listen)"
               else "Listening… (no earphones detected: mic pauses while the phone speaks)")
        captureThread = Thread({ captureLoop() }, "capture").also { it.start() }
    }

    private fun stopSession() {
        running = false
        tts?.stop()
        startBtn.text = "Start"
        liveText.text = ""
        status("Stopped")
    }

    // ---------- Continuous microphone capture + sentence detection ----------

    @SuppressLint("MissingPermission")
    private fun captureLoop() {
        val minBuf = AudioRecord.getMinBufferSize(SAMPLE_RATE, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
        val rec = AudioRecord(
            MediaRecorder.AudioSource.VOICE_COMMUNICATION,  // enables echo cancellation where supported
            SAMPLE_RATE, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT,
            max(minBuf, SAMPLE_RATE * 2)
        )
        if (rec.state != AudioRecord.STATE_INITIALIZED) {
            status("Couldn't open the microphone.")
            runOnUiThread { stopSession() }
            return
        }
        var aec: AcousticEchoCanceler? = null
        try {
            if (AcousticEchoCanceler.isAvailable()) {
                aec = AcousticEchoCanceler.create(rec.audioSessionId)
                aec?.enabled = true
            }
        } catch (_: Exception) {}

        rec.startRecording()
        val frame = ShortArray(FRAME)
        val preRoll = ArrayDeque<ByteArray>()
        val seg = ByteArrayOutputStream()
        var inSpeech = false
        var silence = 0
        var speechFrames = 0
        var sinceInterim = 0
        var noiseFloor = 300.0

        while (running) {
            val n = rec.read(frame, 0, FRAME)
            if (n <= 0) continue

            if (gated()) {               // our own playback may be in the mic: ignore audio
                if (inSpeech) { segId++; clearLive() }
                inSpeech = false; seg.reset(); preRoll.clear(); silence = 0; speechFrames = 0
                continue
            }

            val bytes = toBytes(frame, n)
            var sumSq = 0.0
            for (i in 0 until n) { val s = frame[i].toDouble(); sumSq += s * s }
            val rms = sqrt(sumSq / n)
            val isSpeech = rms > max(noiseFloor * 2.5, 500.0)

            if (!inSpeech) {
                if (!isSpeech) noiseFloor = 0.98 * noiseFloor + 0.02 * rms
                preRoll.addLast(bytes)
                if (preRoll.size > PREROLL_FRAMES) preRoll.removeFirst()
                if (isSpeech) {
                    inSpeech = true
                    segId++; sinceInterim = 0
                    for (b in preRoll) seg.write(b)
                    preRoll.clear()
                    silence = 0; speechFrames = 1
                }
            } else {
                seg.write(bytes)
                if (isSpeech) { silence = 0; speechFrames++ } else silence++
                sinceInterim++

                // Faster mode: every ~1 s of ongoing speech, show a live partial translation (not spoken)
                if (fasterMode && speechFrames >= 25 && sinceInterim >= intervalFrames && interimBusy.compareAndSet(false, true)) {
                    sinceInterim = 0
                    val snapshot = seg.toByteArray()
                    val id = segId
                    interimExecutor.submit {
                        try { handleInterim(snapshot, id) } catch (_: Exception) {} finally { interimBusy.set(false) }
                    }
                }

                val silenceEnd = if (fasterMode) 20 else SILENCE_FRAMES_TO_END   // 400 ms vs 600 ms
                if (silence >= silenceEnd || seg.size() >= MAX_SEGMENT_BYTES) {
                    segId++
                    if (speechFrames >= MIN_SPEECH_FRAMES) {
                        val pcm = seg.toByteArray()
                        executor.submit { try { handleSegment(pcm) } catch (e: Exception) { status("Error: ${e.message}") } }
                    }
                    inSpeech = false; seg.reset(); silence = 0; speechFrames = 0
                }
            }
        }
        try { rec.stop() } catch (_: Exception) {}
        rec.release()
        aec?.release()
    }

    private fun toBytes(f: ShortArray, n: Int): ByteArray {
        val out = ByteArray(n * 2)
        for (i in 0 until n) {
            out[2 * i] = (f[i].toInt() and 0xFF).toByte()
            out[2 * i + 1] = ((f[i].toInt() shr 8) and 0xFF).toByte()
        }
        return out
    }

    // ---------- Recognize -> translate -> speak (runs one sentence at a time, in order) ----------

    private fun handleSegment(pcm: ByteArray) {
        val mine = myLang
        val their = theirLang
        val mode = modeIndex
        val (text, detected) = recognize(pcm, mine, their, mode, quiet = false) ?: return
        if (text.isBlank()) return
        val (dir, out) = translateText(text, detected, mode, their) ?: return
        addLine(if (dir == Direction.THEM_TO_ME) their.name else "Me", text, out)
        clearLive()

        if (dir == Direction.THEM_TO_ME) speakOut(out, mine.tts, loud = false)   // to you (earphones)
        else speakOut(out, their.tts, loud = true)                               // to the other person (loudspeaker)
    }

    // Faster mode: recognise the sentence-so-far and show it live. Never spoken.
    private fun handleInterim(pcm: ByteArray, id: Int) {
        val mode = modeIndex
        val their = theirLang
        val (text, detected) = recognize(pcm, myLang, their, mode, quiet = true) ?: return
        if (text.isBlank() || id != segId) return
        val (dir, out) = translateText(text, detected, mode, their) ?: return
        runOnUiThread {
            if (id == segId && fasterMode) {
                liveText.text = "${if (dir == Direction.THEM_TO_ME) their.name else "Me"}: $text\n   → $out …"
            }
        }
    }

    private fun translateText(text: String, detected: String, mode: Int, their: Lang): Pair<Direction, String>? {
        val dir = when (mode) {
            1 -> Direction.THEM_TO_ME
            2 -> Direction.ME_TO_THEM
            else -> if (langPrefix(detected) == langPrefix(their.stt)) Direction.THEM_TO_ME else Direction.ME_TO_THEM
        }
        val translator = if (dir == Direction.THEM_TO_ME) toMe else toThem
        val ready = if (dir == Direction.THEM_TO_ME) toMeReady else toThemReady
        if (translator == null || !ready) { status("Language pack not ready yet…"); return null }
        return Pair(dir, Tasks.await(translator.translate(text)))
    }

    private fun langPrefix(code: String) = code.lowercase(Locale.ROOT).substringBefore('-')

    private fun clearLive() = runOnUiThread { liveText.text = "" }

    private fun recognize(pcm: ByteArray, mine: Lang, their: Lang, mode: Int, quiet: Boolean): Pair<String, String>? {
        val primary = if (mode == 2) mine.stt else their.stt
        val config = JSONObject()
            .put("encoding", "LINEAR16")
            .put("sampleRateHertz", SAMPLE_RATE)
            .put("languageCode", primary)
            .put("enableAutomaticPunctuation", true)
        if (mode == 0) config.put("alternativeLanguageCodes", JSONArray().put(mine.stt))
        val body = JSONObject()
            .put("config", config)
            .put("audio", JSONObject().put("content", Base64.encodeToString(pcm, Base64.NO_WRAP)))

        val conn = URL("https://speech.googleapis.com/v1/speech:recognize?key=$apiKey")
            .openConnection() as HttpURLConnection
        try {
            conn.requestMethod = "POST"
            conn.connectTimeout = 8000
            conn.readTimeout = 15000
            conn.doOutput = true
            conn.setRequestProperty("Content-Type", "application/json")
            // Needed only if you restricted the API key to this Android app
            conn.setRequestProperty("X-Android-Package", packageName)
            certSha1()?.let { conn.setRequestProperty("X-Android-Cert", it) }
            conn.outputStream.use { it.write(body.toString().toByteArray()) }

            val code = conn.responseCode
            val stream = if (code in 200..299) conn.inputStream else conn.errorStream
            val resp = stream.bufferedReader().use { it.readText() }
            if (code !in 200..299) {
                val msg = try { JSONObject(resp).getJSONObject("error").getString("message") } catch (_: Exception) { "HTTP $code" }
                if (!quiet) status("Speech API error: $msg")
                return null
            }
            val results = JSONObject(resp).optJSONArray("results") ?: return Pair("", primary)
            val sb = StringBuilder()
            var detected = primary
            for (i in 0 until results.length()) {
                val r = results.getJSONObject(i)
                val alt = r.optJSONArray("alternatives")?.optJSONObject(0) ?: continue
                sb.append(alt.optString("transcript")).append(' ')
                if (i == 0) detected = r.optString("languageCode", primary)
            }
            return Pair(sb.toString().trim(), detected)
        } finally {
            conn.disconnect()
        }
    }

    @Suppress("DEPRECATION")
    private fun certSha1(): String? = try {
        val sig = if (Build.VERSION.SDK_INT >= 28) {
            packageManager.getPackageInfo(packageName, PackageManager.GET_SIGNING_CERTIFICATES)
                .signingInfo.apkContentsSigners[0]
        } else {
            packageManager.getPackageInfo(packageName, PackageManager.GET_SIGNATURES).signatures[0]
        }
        MessageDigest.getInstance("SHA-1").digest(sig.toByteArray()).joinToString("") { "%02X".format(it) }
    } catch (_: Exception) { null }

    // ---------- Speaking ----------

    private fun earphonesConnected(): Boolean {
        val am = getSystemService(AUDIO_SERVICE) as AudioManager
        return am.getDevices(AudioManager.GET_DEVICES_OUTPUTS).any {
            it.type == AudioDeviceInfo.TYPE_WIRED_HEADPHONES ||
            it.type == AudioDeviceInfo.TYPE_WIRED_HEADSET ||
            it.type == AudioDeviceInfo.TYPE_USB_HEADSET ||
            it.type == AudioDeviceInfo.TYPE_BLUETOOTH_A2DP ||
            it.type == AudioDeviceInfo.TYPE_BLUETOOTH_SCO ||
            it.type == 23 || // hearing aid
            it.type == 26    // BLE headset
        }
    }

    /**
     * loud = true  -> meant for the other person: played on the phone loudspeaker
     *                 (mic is muted while it plays so it isn't heard again).
     * loud = false -> meant for you: goes to your earphones; mic stays ON.
     * With no earphones connected, everything goes to the speaker and the mic is muted during playback.
     */
    private fun speakOut(text: String, locale: Locale, loud: Boolean) {
        val engine = tts ?: return
        val result = engine.setLanguage(locale)
        if (result == TextToSpeech.LANG_MISSING_DATA || result == TextToSpeech.LANG_NOT_SUPPORTED) {
            status("Voice for ${locale.displayLanguage} isn't installed (Settings → Text-to-speech).")
            return
        }
        val id = "u${System.nanoTime()}"
        val earphones = earphonesConnected()
        if (loud && earphones) {
            gate(id)
            val f = File(cacheDir, "$id.wav")
            synthFiles[id] = f
            engine.synthesizeToFile(text, null, f, id)   // then played on the loudspeaker
        } else {
            if (loud || !earphones) gate(id)
            engine.speak(text, TextToSpeech.QUEUE_ADD, null, id)
        }
    }

    private fun playOnSpeaker(file: File, id: String) {
        try {
            val mp = MediaPlayer()
            mp.setAudioAttributes(AudioAttributes.Builder()
                .setUsage(AudioAttributes.USAGE_MEDIA)
                .setContentType(AudioAttributes.CONTENT_TYPE_SPEECH).build())
            mp.setDataSource(file.path)
            if (Build.VERSION.SDK_INT >= 28) {
                val am = getSystemService(AUDIO_SERVICE) as AudioManager
                am.getDevices(AudioManager.GET_DEVICES_OUTPUTS)
                    .firstOrNull { it.type == AudioDeviceInfo.TYPE_BUILTIN_SPEAKER }
                    ?.let { mp.setPreferredDevice(it) }
            }
            mp.setOnCompletionListener { it.release(); file.delete(); ungate(id) }
            mp.setOnErrorListener { p, _, _ -> p.release(); file.delete(); ungate(id); true }
            mp.prepare()
            mp.start()
        } catch (_: Exception) {
            file.delete(); ungate(id)
        }
    }

    private fun finishFailed(id: String?) {
        id ?: return
        synthFiles.remove(id)?.delete()
        ungate(id)
    }

    private fun gate(id: String) { gateIds.add(id); gateCount.incrementAndGet() }
    private fun ungate(id: String) {
        if (gateIds.remove(id) && gateCount.decrementAndGet() <= 0) {
            gateCount.set(0)
            gateUntil = SystemClock.uptimeMillis() + 500   // short tail so the last echo isn't heard
        }
    }
    private fun gated() = gateCount.get() > 0 || SystemClock.uptimeMillis() < gateUntil

    // ---------- UI helpers ----------

    private fun status(msg: String) = runOnUiThread { statusText.text = msg }

    private fun addLine(who: String, heard: String, translated: String) = runOnUiThread {
        logText.append("$who: $heard\n   → $translated\n\n")
        scroll.post { scroll.fullScroll(View.FOCUS_DOWN) }
    }

    override fun onDestroy() {
        running = false
        executor.shutdownNow()
        interimExecutor.shutdownNow()
        tts?.shutdown()
        toMe?.close(); toThem?.close()
        super.onDestroy()
    }
}
