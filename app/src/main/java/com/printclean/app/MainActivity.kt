package com.printclean.app

import android.Manifest
import android.app.Activity
import android.app.AlertDialog
import android.content.ContentValues
import android.content.ContentUris
import android.content.Context
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Matrix
import android.graphics.pdf.PdfRenderer
import android.media.ExifInterface
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.provider.MediaStore
import android.provider.OpenableColumns
import android.provider.Settings
import android.view.View
import android.widget.ArrayAdapter
import android.widget.Button
import android.widget.CheckBox
import android.widget.LinearLayout
import android.widget.ListView
import android.widget.ProgressBar
import android.widget.SeekBar
import android.widget.Spinner
import android.widget.TextView
import android.widget.Toast
import java.io.ByteArrayOutputStream
import java.io.OutputStream
import java.text.SimpleDateFormat
import java.util.ArrayList
import java.util.Date
import java.util.Locale
import java.util.zip.Deflater
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow

class Item(val uri: Uri, val name: String, val isPdf: Boolean, val size: Long)
class PageData(val w: Int, val h: Int, val kind: Int, val data: ByteArray) // kind 0 = 1-bit flate gray, 1 = jpeg rgb
class Result(val bytes: ByteArray?, val met: Boolean, val pages: Int, val err: String)

class Bg(val small: FloatArray, val sw: Int, val sh: Int, val f: Int) {
    fun at(x: Int, y: Int): Float {
        var fx = (x + 0.5f) / f - 0.5f
        var fy = (y + 0.5f) / f - 0.5f
        if (fx < 0f) fx = 0f
        if (fy < 0f) fy = 0f
        if (fx > sw - 1) fx = (sw - 1).toFloat()
        if (fy > sh - 1) fy = (sh - 1).toFloat()
        val x0 = fx.toInt()
        val y0 = fy.toInt()
        val x1 = min(x0 + 1, sw - 1)
        val y1 = min(y0 + 1, sh - 1)
        val ax = fx - x0
        val ay = fy - y0
        val a = small[y0 * sw + x0] * (1 - ax) + small[y0 * sw + x1] * ax
        val b = small[y1 * sw + x0] * (1 - ax) + small[y1 * sw + x1] * ax
        return max(1f, a * (1 - ay) + b * ay)
    }
}

object Fx {
    private fun maxFilter(a: FloatArray, w: Int, h: Int, r: Int): FloatArray {
        val t = FloatArray(w * h)
        val o = FloatArray(w * h)
        for (y in 0 until h) for (x in 0 until w) {
            var m = 0f
            for (k in max(0, x - r)..min(w - 1, x + r)) m = max(m, a[y * w + k])
            t[y * w + x] = m
        }
        for (y in 0 until h) for (x in 0 until w) {
            var m = 0f
            for (k in max(0, y - r)..min(h - 1, y + r)) m = max(m, t[k * w + x])
            o[y * w + x] = m
        }
        return o
    }

    private fun boxBlur(a: FloatArray, w: Int, h: Int, r: Int): FloatArray {
        val t = FloatArray(w * h)
        val o = FloatArray(w * h)
        for (y in 0 until h) for (x in 0 until w) {
            var s = 0f
            var n = 0
            for (k in max(0, x - r)..min(w - 1, x + r)) { s += a[y * w + k]; n++ }
            t[y * w + x] = s / n
        }
        for (y in 0 until h) for (x in 0 until w) {
            var s = 0f
            var n = 0
            for (k in max(0, y - r)..min(h - 1, y + r)) { s += t[k * w + x]; n++ }
            o[y * w + x] = s / n
        }
        return o
    }

    private fun estimateBg(gray: ByteArray, w: Int, h: Int): Bg {
        val f = 8
        val sw = max(1, w / f)
        val sh = max(1, h / f)
        var s = FloatArray(sw * sh)
        for (y in 0 until sh) for (x in 0 until sw) {
            var sum = 0
            var n = 0
            val y0 = y * f
            val x0 = x * f
            for (yy in y0 until min(h, y0 + f)) for (xx in x0 until min(w, x0 + f)) {
                sum += gray[yy * w + xx].toInt() and 0xFF
                n++
            }
            s[y * sw + x] = if (n > 0) sum.toFloat() / n else 255f
        }
        s = maxFilter(s, sw, sh, 4)
        s = boxBlur(s, sw, sh, 4)
        s = boxBlur(s, sw, sh, 4)
        return Bg(s, sw, sh, f)
    }

    private fun deflate(b: ByteArray): ByteArray {
        val d = Deflater(9)
        d.setInput(b)
        d.finish()
        val bo = ByteArrayOutputStream(b.size / 8 + 1024)
        val buf = ByteArray(65536)
        while (!d.finished()) {
            val n = d.deflate(buf)
            bo.write(buf, 0, n)
        }
        d.end()
        return bo.toByteArray()
    }

    private fun jpeg(bmp: Bitmap, q: Int): ByteArray {
        val bo = ByteArrayOutputStream()
        bmp.compress(Bitmap.CompressFormat.JPEG, q, bo)
        return bo.toByteArray()
    }

    private fun lv(v: Int, b: Float): Int {
        val n = min(1f, v / b)
        val t = ((n - 0.15f) / 0.80f).coerceIn(0f, 1f)
        return (t.pow(1.1f) * 255f).toInt().coerceIn(0, 255)
    }

    // mode: 0 original, 1 B/W document, 2 clean gray, 3 enhanced color
    fun process(bmp: Bitmap, mode: Int, dark: Int, q: Int): PageData {
        val w = bmp.width
        val h = bmp.height
        if (mode == 0) return PageData(w, h, 1, jpeg(bmp, q))
        val px = IntArray(w * h)
        bmp.getPixels(px, 0, w, 0, 0, w, h)
        val gray = ByteArray(w * h)
        for (i in px.indices) {
            val c = px[i]
            val r = (c shr 16) and 255
            val g = (c shr 8) and 255
            val b = c and 255
            gray[i] = ((r * 299 + g * 587 + b * 114) / 1000).toByte()
        }
        val bg = estimateBg(gray, w, h)
        val thr = 0.60f + 0.30f * dark / 100f
        if (mode == 1) {
            val rb = (w + 7) / 8
            val raw = ByteArray(rb * h)
            val pad = rb * 8 - w
            for (y in 0 until h) {
                val base = y * rb
                for (x in 0 until w) {
                    val g = gray[y * w + x].toInt() and 0xFF
                    if (g / bg.at(x, y) >= thr) {
                        val idx = base + (x shr 3)
                        raw[idx] = (raw[idx].toInt() or (0x80 shr (x and 7))).toByte()
                    }
                }
                if (pad > 0) {
                    val idx = base + rb - 1
                    raw[idx] = (raw[idx].toInt() or ((1 shl pad) - 1)).toByte()
                }
            }
            return PageData(w, h, 0, deflate(raw))
        }
        for (y in 0 until h) for (x in 0 until w) {
            val i = y * w + x
            val b = bg.at(x, y)
            if (mode == 2) {
                val g = gray[i].toInt() and 0xFF
                val n = min(1f, g / b)
                val t = ((n - 0.25f) / (thr + 0.05f - 0.25f)).coerceIn(0f, 1f)
                val v = (t.pow(1.3f) * 255f).toInt().coerceIn(0, 255)
                px[i] = (0xFF shl 24) or (v shl 16) or (v shl 8) or v
            } else {
                val c = px[i]
                val r = lv((c shr 16) and 255, b)
                val g = lv((c shr 8) and 255, b)
                val bl = lv(c and 255, b)
                px[i] = (0xFF shl 24) or (r shl 16) or (g shl 8) or bl
            }
        }
        val out = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        out.setPixels(px, 0, w, 0, 0, w, h)
        val res = PageData(w, h, 1, jpeg(out, q))
        out.recycle()
        return res
    }
}

fun writePdf(out: OutputStream, pages: List<PageData>) {
    var pos = 0L
    val offs = ArrayList<Long>()
    fun w(b: ByteArray) { out.write(b); pos += b.size }
    fun s(t: String) { w(t.toByteArray(Charsets.ISO_8859_1)) }
    s("%PDF-1.4\n")
    offs.add(pos); s("1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n")
    val kids = pages.indices.joinToString(" ") { "${3 + 3 * it} 0 R" }
    offs.add(pos); s("2 0 obj\n<< /Type /Pages /Kids [$kids] /Count ${pages.size} >>\nendobj\n")
    for ((i, p) in pages.withIndex()) {
        val longSide = 842.0
        val pw = if (p.w >= p.h) longSide else longSide * p.w / p.h
        val ph = if (p.w >= p.h) longSide * p.h / p.w else longSide
        val pws = String.format(Locale.US, "%.2f", pw)
        val phs = String.format(Locale.US, "%.2f", ph)
        val po = 3 + 3 * i
        val co = po + 1
        val io = po + 2
        offs.add(pos)
        s("$po 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 $pws $phs] /Resources << /XObject << /Im0 $io 0 R >> >> /Contents $co 0 R >>\nendobj\n")
        val content = "q $pws 0 0 $phs 0 0 cm /Im0 Do Q\n"
        offs.add(pos)
        s("$co 0 obj\n<< /Length ${content.length} >>\nstream\n" + content + "endstream\nendobj\n")
        offs.add(pos)
        val dict = if (p.kind == 0) "/ColorSpace /DeviceGray /BitsPerComponent 1 /Filter /FlateDecode"
        else "/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode"
        s("$io 0 obj\n<< /Type /XObject /Subtype /Image /Width ${p.w} /Height ${p.h} $dict /Length ${p.data.size} >>\nstream\n")
        w(p.data)
        s("\nendstream\nendobj\n")
    }
    val xpos = pos
    s("xref\n0 ${offs.size + 1}\n0000000000 65535 f \n")
    for (o in offs) s(String.format(Locale.US, "%010d 00000 n \n", o))
    s("trailer\n<< /Size ${offs.size + 1} /Root 1 0 R >>\nstartxref\n$xpos\n%%EOF\n")
}

class MainActivity : Activity() {
    private val items = ArrayList<Item>()
    private lateinit var list: ListView
    private lateinit var adapter: ArrayAdapter<String>
    private lateinit var filterSpin: Spinner
    private lateinit var sizeSpin: Spinner
    private lateinit var seek: SeekBar
    private lateinit var merge: CheckBox
    private lateinit var startBtn: Button
    private lateinit var shareBtn: Button
    private lateinit var statusTv: TextView
    private lateinit var progress: ProgressBar
    private var pendingRecent = false
    private var lastUris = ArrayList<Uri>()

    private val REQ_PICK = 1
    private val REQ_PERM = 2
    private val REQ_WRITE = 3

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.layoutDirection = View.LAYOUT_DIRECTION_RTL
        root.setPadding(dp(12), dp(12), dp(12), dp(12))

        fun btn(t: String, f: () -> Unit): Button {
            val b = Button(this)
            b.text = t
            b.transformationMethod = null
            b.setOnClickListener { f() }
            return b
        }
        fun row(vararg v: View): LinearLayout {
            val r = LinearLayout(this)
            r.orientation = LinearLayout.HORIZONTAL
            for (x in v) r.addView(x, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
            return r
        }

        root.addView(row(btn("۵۰ فایل اخیر") { recent() }, btn("انتخاب فایل...") { pick() }))
        root.addView(row(btn("انتخاب همه") { for (i in 0 until items.size) list.setItemChecked(i, true) },
            btn("پاک کردن انتخاب") { list.clearChoices(); adapter.notifyDataSetChanged() }))

        list = ListView(this)
        list.choiceMode = ListView.CHOICE_MODE_MULTIPLE
        adapter = ArrayAdapter(this, android.R.layout.simple_list_item_multiple_choice, ArrayList<String>())
        list.adapter = adapter
        root.addView(list, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        filterSpin = Spinner(this)
        filterSpin.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item,
            arrayOf("بدون فیلتر", "سیاه‌وسفید سند (واضح‌ترین و کم‌حجم‌ترین)", "خاکستری یکدست", "رنگی شفاف‌شده"))
        filterSpin.setSelection(1)
        root.addView(filterSpin)

        sizeSpin = Spinner(this)
        sizeSpin.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item,
            arrayOf("حجم خروجی: زیر ۱ مگابایت", "حجم خروجی: زیر ۲ مگابایت", "حجم خروجی: زیر ۳ مگابایت",
                "حجم خروجی: زیر ۵ مگابایت", "بدون محدودیت (بهترین کیفیت)"))
        sizeSpin.setSelection(1)
        root.addView(sizeSpin)

        val tv = TextView(this)
        tv.text = "تیرگی متن / شدت فیلتر"
        root.addView(tv)
        seek = SeekBar(this)
        seek.max = 100
        seek.progress = 50
        root.addView(seek)

        merge = CheckBox(this)
        merge.text = "ادغام همه فایل‌ها در یک PDF"
        merge.isChecked = true
        root.addView(merge)

        progress = ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal)
        progress.isIndeterminate = true
        progress.visibility = View.GONE
        root.addView(progress)

        statusTv = TextView(this)
        statusTv.text = "فایل‌ها را انتخاب کنید. خروجی در پوشه Download/PrintClean ذخیره می‌شود."
        root.addView(statusTv)

        startBtn = btn("ادغام و فشرده‌سازی") { start() }
        startBtn.textSize = 18f
        root.addView(startBtn)

        shareBtn = btn("اشتراک‌گذاری فایل خروجی") { share() }
        shareBtn.visibility = View.GONE
        root.addView(shareBtn)

        setContentView(root)
    }

    override fun onResume() {
        super.onResume()
        if (pendingRecent && Build.VERSION.SDK_INT >= 30 && Environment.isExternalStorageManager()) {
            pendingRecent = false
            loadRecent()
        }
    }

    private fun label(it: Item): String {
        val kb = if (it.size > 0) " (" + (it.size / 1024) + " KB)" else ""
        return (if (it.isPdf) "PDF  " else "IMG  ") + it.name + kb
    }

    private fun describe(uri: Uri): Item {
        var name = "file"
        var size = 0L
        try {
            contentResolver.query(uri, null, null, null, null)?.use { c ->
                if (c.moveToFirst()) {
                    val ni = c.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                    val si = c.getColumnIndex(OpenableColumns.SIZE)
                    if (ni >= 0) name = c.getString(ni) ?: name
                    if (si >= 0 && !c.isNull(si)) size = c.getLong(si)
                }
            }
        } catch (e: Exception) { }
        val isPdf = contentResolver.getType(uri) == "application/pdf" || name.lowercase().endsWith(".pdf")
        return Item(uri, name, isPdf, size)
    }

    private fun pick() {
        val i = Intent(Intent.ACTION_OPEN_DOCUMENT)
        i.addCategory(Intent.CATEGORY_OPENABLE)
        i.type = "*/*"
        i.putExtra(Intent.EXTRA_MIME_TYPES, arrayOf("application/pdf", "image/*"))
        i.putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
        startActivityForResult(i, REQ_PICK)
    }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (requestCode != REQ_PICK || resultCode != RESULT_OK || data == null) return
        val uris = ArrayList<Uri>()
        val cd = data.clipData
        if (cd != null) {
            for (k in 0 until cd.itemCount) uris.add(cd.getItemAt(k).uri)
        } else if (data.data != null) uris.add(data.data!!)
        for (u in uris) {
            val it = describe(u)
            items.add(it)
            adapter.add(label(it))
            list.setItemChecked(items.size - 1, true)
        }
        statusTv.text = "${items.size} فایل در فهرست"
    }

    private fun recent() {
        if (Build.VERSION.SDK_INT >= 30) {
            if (!Environment.isExternalStorageManager()) {
                AlertDialog.Builder(this)
                    .setMessage("برای نمایش ۵۰ فایل PDF و عکس اخیر، اندروید باید اجازه «دسترسی به همه فایل‌ها» را بدهد. در صفحه بعد، کلید را روشن کنید و برگردید.")
                    .setPositiveButton("ادامه") { _, _ ->
                        pendingRecent = true
                        val i = Intent(Settings.ACTION_MANAGE_APP_ALL_FILES_ACCESS_PERMISSION)
                        i.data = Uri.parse("package:$packageName")
                        startActivity(i)
                    }
                    .setNegativeButton("لغو", null).show()
                return
            }
            loadRecent()
        } else {
            if (checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE) != PackageManager.PERMISSION_GRANTED) {
                requestPermissions(arrayOf(Manifest.permission.READ_EXTERNAL_STORAGE), REQ_PERM)
            } else loadRecent()
        }
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (grantResults.isNotEmpty() && grantResults[0] == PackageManager.PERMISSION_GRANTED) {
            if (requestCode == REQ_PERM) loadRecent()
            if (requestCode == REQ_WRITE) start()
        }
    }

    private fun loadRecent() {
        val base = MediaStore.Files.getContentUri("external")
        val mime = MediaStore.Files.FileColumns.MIME_TYPE
        val proj = arrayOf(MediaStore.Files.FileColumns._ID, MediaStore.Files.FileColumns.DISPLAY_NAME,
            mime, MediaStore.Files.FileColumns.SIZE)
        list.clearChoices()
        adapter.clear()
        items.clear()
        try {
            val c = contentResolver.query(base, proj, "$mime = ? OR $mime LIKE ?",
                arrayOf("application/pdf", "image/%"), MediaStore.Files.FileColumns.DATE_ADDED + " DESC")
            var n = 0
            c?.use {
                while (it.moveToNext() && n < 50) {
                    val id = it.getLong(0)
                    val name = it.getString(1) ?: "file"
                    val mt = it.getString(2) ?: ""
                    val size = it.getLong(3)
                    if (!mt.contains("pdf") && size < 10000) continue
                    items.add(Item(ContentUris.withAppendedId(base, id), name, mt.contains("pdf"), size))
                    adapter.add(label(items[items.size - 1]))
                    n++
                }
            }
        } catch (e: Exception) {
            Toast.makeText(this, "خطا در خواندن فایل‌ها: " + e.message, Toast.LENGTH_LONG).show()
        }
        statusTv.text = "${items.size} فایل اخیر نمایش داده شد. فایل‌های دلخواه را تیک بزنید."
    }

    private fun ui(f: () -> Unit) { runOnUiThread { f() } }

    private fun start() {
        if (Build.VERSION.SDK_INT < 29 && checkSelfPermission(Manifest.permission.WRITE_EXTERNAL_STORAGE) != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(arrayOf(Manifest.permission.WRITE_EXTERNAL_STORAGE), REQ_WRITE)
            return
        }
        val sel = ArrayList<Item>()
        val cp = list.checkedItemPositions
        for (i in 0 until items.size) if (cp.get(i)) sel.add(items[i])
        if (sel.isEmpty()) {
            Toast.makeText(this, "ابتدا فایل انتخاب کنید", Toast.LENGTH_SHORT).show()
            return
        }
        val mode = filterSpin.selectedItemPosition
        val dark = seek.progress
        val target = longArrayOf(950_000L, 1_900_000L, 2_850_000L, 4_750_000L, 0L)[sizeSpin.selectedItemPosition]
        startBtn.isEnabled = false
        shareBtn.visibility = View.GONE
        progress.visibility = View.VISIBLE
        val doMerge = merge.isChecked
        Thread {
            try {
                val groups: List<List<Item>> = if (doMerge) listOf(sel) else sel.map { listOf(it) }
                val outs = ArrayList<Uri>()
                val report = StringBuilder()
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                for (g in groups) {
                    val res = buildPdf(g, mode, dark, target)
                    if (res.bytes == null) {
                        report.append("ناموفق: ").append(g[0].name).append(" ").append(res.err).append("\n")
                        continue
                    }
                    val name = if (doMerge) "PrintClean_$stamp.pdf" else g[0].name.substringBeforeLast('.') + "_clean.pdf"
                    val u = save(res.bytes, name)
                    if (u != null) outs.add(u)
                    val kb = res.bytes.size / 1024
                    report.append(name).append(" — ").append(res.pages).append(" صفحه، ").append(kb).append(" KB")
                    if (!res.met) report.append(" (به حجم هدف نرسید)")
                    if (res.err.isNotEmpty()) report.append(" | هشدار: ").append(res.err)
                    report.append("\n")
                }
                ui {
                    lastUris = outs
                    progress.visibility = View.GONE
                    startBtn.isEnabled = true
                    statusTv.text = "تمام شد. محل ذخیره: Download/PrintClean"
                    if (outs.isNotEmpty() && Build.VERSION.SDK_INT >= 29) shareBtn.visibility = View.VISIBLE
                    AlertDialog.Builder(this).setTitle("نتیجه").setMessage(report.toString())
                        .setPositiveButton("باشه", null).show()
                }
            } catch (e: Throwable) {
                ui {
                    progress.visibility = View.GONE
                    startBtn.isEnabled = true
                    statusTv.text = "خطا: " + e.toString()
                }
            }
        }.start()
    }

    private fun buildPdf(group: List<Item>, mode: Int, dark: Int, target: Long): Result {
        val rungs = if (mode == 1)
            listOf(2480 to 0, 2100 to 0, 1800 to 0, 1500 to 0, 1200 to 0, 1000 to 0)
        else
            listOf(2000 to 72, 1800 to 62, 1600 to 52, 1400 to 44, 1200 to 36, 1000 to 30)
        var idx = 0
        while (true) {
            val dim = rungs[idx].first
            val q = rungs[idx].second
            val pages = ArrayList<PageData>()
            val errs = ArrayList<String>()
            val pass = idx + 1
            renderItems(group, dim, errs) { bmp ->
                pages.add(Fx.process(bmp, mode, dark, q))
                ui { statusTv.text = "مرحله $pass — صفحه ${pages.size}" }
            }
            if (pages.isEmpty()) return Result(null, false, 0, errs.joinToString(", "))
            val bo = ByteArrayOutputStream()
            writePdf(bo, pages)
            val size = bo.size().toLong()
            val last = idx == rungs.size - 1
            if (target == 0L || size <= target || last)
                return Result(bo.toByteArray(), target == 0L || size <= target, pages.size, errs.joinToString(", "))
            idx = min(rungs.size - 1, idx + (if (size > target * 2) 2 else 1))
        }
    }

    private fun renderItems(group: List<Item>, maxDim: Int, errs: ArrayList<String>, cb: (Bitmap) -> Unit) {
        for (it in group) {
            try {
                if (it.isPdf) {
                    val pfd = contentResolver.openFileDescriptor(it.uri, "r")
                    if (pfd == null) { errs.add(it.name); continue }
                    val r = PdfRenderer(pfd)
                    for (i in 0 until r.pageCount) {
                        val p = r.openPage(i)
                        val sc = maxDim.toFloat() / max(p.width, p.height)
                        val bw = max(1, (p.width * sc).toInt())
                        val bh = max(1, (p.height * sc).toInt())
                        val b = Bitmap.createBitmap(bw, bh, Bitmap.Config.ARGB_8888)
                        b.eraseColor(Color.WHITE)
                        p.render(b, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                        p.close()
                        cb(b)
                        b.recycle()
                    }
                    r.close()
                    pfd.close()
                } else {
                    val b = decodeImage(it.uri, maxDim)
                    if (b == null) { errs.add(it.name); continue }
                    cb(b)
                    b.recycle()
                }
            } catch (e: Exception) {
                errs.add(it.name)
            }
        }
    }

    private fun decodeImage(uri: Uri, maxDim: Int): Bitmap? {
        val o = BitmapFactory.Options()
        o.inJustDecodeBounds = true
        contentResolver.openInputStream(uri)?.use { BitmapFactory.decodeStream(it, null, o) }
        if (o.outWidth <= 0) return null
        var s = 1
        while (max(o.outWidth, o.outHeight) / (s * 2) >= maxDim) s *= 2
        val o2 = BitmapFactory.Options()
        o2.inSampleSize = s
        var b: Bitmap = contentResolver.openInputStream(uri)?.use { BitmapFactory.decodeStream(it, null, o2) } ?: return null
        var orient = 1
        try {
            contentResolver.openInputStream(uri)?.use {
                orient = ExifInterface(it).getAttributeInt(ExifInterface.TAG_ORIENTATION, 1)
            }
        } catch (e: Exception) { }
        val deg = when (orient) { 6 -> 90f; 3 -> 180f; 8 -> 270f; else -> 0f }
        if (deg != 0f) {
            val m = Matrix()
            m.postRotate(deg)
            b = Bitmap.createBitmap(b, 0, 0, b.width, b.height, m, true)
        }
        val big = max(b.width, b.height)
        if (big > maxDim) {
            val sc = maxDim.toFloat() / big
            b = Bitmap.createScaledBitmap(b, max(1, (b.width * sc).toInt()), max(1, (b.height * sc).toInt()), true)
        }
        if (b.hasAlpha() || b.config != Bitmap.Config.ARGB_8888) {
            val c = Bitmap.createBitmap(b.width, b.height, Bitmap.Config.ARGB_8888)
            val cv = Canvas(c)
            cv.drawColor(Color.WHITE)
            cv.drawBitmap(b, 0f, 0f, null)
            b = c
        }
        return b
    }

    private fun save(bytes: ByteArray, name: String): Uri? {
        if (Build.VERSION.SDK_INT >= 29) {
            val v = ContentValues()
            v.put(MediaStore.Downloads.DISPLAY_NAME, name)
            v.put(MediaStore.Downloads.MIME_TYPE, "application/pdf")
            v.put(MediaStore.Downloads.RELATIVE_PATH, Environment.DIRECTORY_DOWNLOADS + "/PrintClean")
            val u = contentResolver.insert(MediaStore.Downloads.EXTERNAL_CONTENT_URI, v) ?: return null
            contentResolver.openOutputStream(u)?.use { it.write(bytes) }
            return u
        }
        val dir = java.io.File(Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_DOWNLOADS), "PrintClean")
        dir.mkdirs()
        val f = java.io.File(dir, name)
        f.outputStream().use { it.write(bytes) }
        return Uri.fromFile(f)
    }

    private fun share() {
        if (lastUris.isEmpty()) return
        val i: Intent
        if (lastUris.size == 1) {
            i = Intent(Intent.ACTION_SEND)
            i.putExtra(Intent.EXTRA_STREAM, lastUris[0])
        } else {
            i = Intent(Intent.ACTION_SEND_MULTIPLE)
            i.putParcelableArrayListExtra(Intent.EXTRA_STREAM, lastUris)
        }
        i.type = "application/pdf"
        i.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        startActivity(Intent.createChooser(i, "اشتراک‌گذاری"))
    }
}
