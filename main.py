# -*- coding: utf-8 -*-
"""
SOKAK DÖVÜŞÇÜLERİ  -  Street Fighter tarzı dokunmatik dövüş oyunu
Pydroid 3 (Android) için tek dosya. Sadece pygame gerekir (Pydroid: Pip > pygame).
Resim / ses dosyası YOKTUR: karakterler, sahneler ve sesler kodla üretilir.
v8: MÜZİK VE VURUŞ SESLERİ - her ülkenin kendi müziği; yumruk, tekme, blok ve
  darbe sesleri. Ayarlardan müzik açılıp kapatılabilir.
v7: DÜNYA TURU - maçı kazanınca dünya haritası açılır, uçak sıradaki rakibin ülkesine
  uçar ve dövüş kendiliğinden başlar.
v6: CANLI ARKA PLAN - tezahürat eden seyirciler, geçen araçlar, balon/uçak/helikopter,
  havai fişek ve fotoğraf flaşları.
v5: GERÇEK 3B GÖRÜNÜM - perspektif kamera, ışıklandırma, derinlik, dönen/yakınlaşan kamera;
  karakterler ve sahne saf pygame ile 3B mesh olarak çizilir (telefon yavaşsa detay otomatik düşer).

OYUN AKIŞI: karakterini seç -> diğer 9 dövüşçüyü sırayla yen (kazandığın maç sayısı
  ekranın üstünde görünür) -> 10. rakip: seçilemeyen 4 kollu FİNAL BOSS (VOREX).

KONTROLLER (yatay ekran, çoklu dokunuş):
  Sol taraf : ◄ ► yürü (rakipten uzağa basılı tutarsan BLOK), ▲ zıpla, ▼ çömel
  Sağ taraf : KY küçük yumruk, BY büyük yumruk, KT küçük tekme, BT büyük tekme
  BÜYÜ      : vuruş tuşlarından HERHANGİ İKİSİNE AYNI ANDA bas (mana gerekir)
"""
import os
import sys
import math
import random
import struct
import json
import array
import threading

os.environ["SDL_HINT_ORIENTATIONS"] = "LandscapeLeft LandscapeRight"
import pygame

# ----------------------------------------------------------------------------
# SABİTLER
# ----------------------------------------------------------------------------
VH = 540                # sanal yükseklik (genişlik ekran oranına göre değişir)
FPS = 60
GROUND = 372            # ayakların bastığı çizgi
GRAV = 0.78
JUMP_V = -14.0
PAD = 46                # arena kenar boşluğu
CHORD_WIN = 7           # iki tuş "aynı anda" sayılma penceresi (kare)
ROUND_TIME = 60
HURT_W = 21
H_STAND = 150
H_CROUCH = 104
OUTLINE = (18, 14, 24)
PAUSE_Y = 160           # duraklatma düğmesi (üstte kazanılan maç sayacı var)
NORMAL_THEMES = 4       # sıradan sahneler; 5. sahne sadece Boss'a ait
CONFETTI = ((255, 215, 60), (255, 90, 90), (90, 200, 255),
            (120, 255, 140), (255, 150, 230), (255, 255, 255))

NOINP = dict(move=0, jump=False, down=False, attack=None, special=False)


def clamp(v, a, b):
    return a if v < a else (b if v > b else v)


def lerp(a, b, t):
    return a + (b - a) * t


def mix(c1, c2, k):
    return (int(c1[0] + (c2[0] - c1[0]) * k),
            int(c1[1] + (c2[1] - c1[1]) * k),
            int(c1[2] + (c2[2] - c1[2]) * k))


def ip(p):
    return (int(p[0]), int(p[1]))


def boxes_overlap(a, b):
    return a[0] < b[2] and a[2] > b[0] and a[1] < b[3] and a[3] > b[1]


# ----------------------------------------------------------------------------
# 3B MOTOR (saf pygame): perspektif kamera, ışıklandırma, hafif mesh çizimi
#   Dünya: x sağ, y aşağı, z derinlik (kameradan uzağa). Dövüşçüler z=0 şeridinde
#   durur, böylece oyun mantığı (2B) hiç değişmez; sadece görüntü 3B'dir.
# ----------------------------------------------------------------------------
QUAL = [2]              # 0 düşük, 1 orta, 2 yüksek (oyun yavaşsa otomatik düşer)
YAW_EPS = 0.30          # dövüşçüler kameraya doğru hafif (3/4) dönük durur
_LW = (-0.40, -0.80, -0.45)
_LN = math.sqrt(_LW[0] ** 2 + _LW[1] ** 2 + _LW[2] ** 2)
LIGHT_W = (_LW[0] / _LN, _LW[1] / _LN, _LW[2] / _LN)    # ışığa doğru yön


class Cam(object):
    """Hedef noktasının etrafında dönen (yörünge) perspektif kamera."""

    def __init__(self, VW, ground_y=None, anchor_y=None):
        self.VW = VW
        self.D = 1250.0
        gy = GROUND if ground_y is None else ground_y
        self.tx = VW / 2.0
        self.ty = gy - 90.0                  # dünyada bakılan nokta (zeminden 90 yukarıda)
        self.anchor = float(gy if anchor_y is None else anchor_y)   # hedefin zemin noktasının EKRAN y'si
        self.zoom = 1.0
        self.yaw = 0.0
        self.pitch = 0.10
        self.X0 = VW / 2.0
        self.Y0 = 0.0
        self.sync()

    def sync(self):
        self.cy = math.cos(self.yaw)
        self.sy = math.sin(self.yaw)
        self.cp = math.cos(self.pitch)
        self.sp = math.sin(self.pitch)
        self.f = self.zoom * self.D
        s = self.f / (self.D + 90.0 * self.sp)
        self.Y0 = self.anchor - 90.0 * self.cp * s     # hedefin zemin noktası ekranda anchor'da kalır
        self.L = self.rot(LIGHT_W[0], LIGHT_W[1], LIGHT_W[2])

    def dz(self, x, z):
        """Sadece yatay derinlik (boyama sırası için; yükseklik karışmaz)."""
        return -(x - self.tx) * self.sy + z * self.cy

    def proj(self, x, y, z=0.0):
        px = x - self.tx
        py = y - self.ty
        qx = px * self.cy + z * self.sy
        q0 = -px * self.sy + z * self.cy
        qy = py * self.cp - q0 * self.sp
        qz = q0 * self.cp + py * self.sp
        s = self.f / (self.D + qz)
        return (self.X0 + qx * s, self.Y0 + qy * s, s, qz)

    def qz(self, x, y, z=0.0):
        px = x - self.tx
        py = y - self.ty
        q0 = -px * self.sy + z * self.cy
        return q0 * self.cp + py * self.sp

    def rot(self, x, y, z):
        q0 = -x * self.sy + z * self.cy
        return (x * self.cy + z * self.sy, y * self.cp - q0 * self.sp, q0 * self.cp + y * self.sp)


def _tri(n):
    cs, sn, cm, sm = [], [], [], []
    for i in range(n):
        a = 2.0 * math.pi * i / n - math.pi / n
        m = 2.0 * math.pi * i / n
        cs.append(math.cos(a))
        sn.append(math.sin(a))
        cm.append(math.cos(m))
        sm.append(math.sin(m))
    return cs, sn, cm, sm


TRI = dict((n, _tri(n)) for n in (4, 5, 6, 8, 10))
RV = dict((n, 1.0 / math.cos(math.pi / n)) for n in TRI)

_SH = {}


def shade(base, I):
    """Düz gölgelendirme: ışık şiddeti I (-1..1) -> önbellekli renk."""
    t = (I + 0.35) / 1.35
    k = 0 if t < 0 else (8 if t > 1 else int(t * 8 + 0.5))
    key = (base, k)
    c = _SH.get(key)
    if c is None:
        if k <= 4:
            c = mix((base[0] * 0.54, base[1] * 0.54, base[2] * 0.70), base, k / 4.0)
        else:
            c = mix(base, (255, 255, 255), (k - 4) / 4.0 * 0.30)
        if len(_SH) > 4000:
            _SH.clear()
        _SH[key] = c
    return c


def draw_ball(surf, cam, sx, sy, R, base, ol=2):
    """Gölgelendirilmiş küre (eklemler, yumruklar, kafa)."""
    if R < 1.0:
        return
    ix = int(sx)
    iy = int(sy)
    Ri = int(R + 0.5)
    pygame.draw.circle(surf, OUTLINE, (ix, iy), Ri + ol)
    q = QUAL[0]
    if q == 0:
        pygame.draw.circle(surf, shade(base, 0.2), (ix, iy), Ri)
        return
    lx = cam.L[0]
    ly = cam.L[1]
    pygame.draw.circle(surf, shade(base, -0.55), (ix, iy), Ri)
    pygame.draw.circle(surf, shade(base, 0.3), (int(sx + lx * R * 0.18), int(sy + ly * R * 0.18)),
                       max(1, int(R * 0.82)))
    if q >= 2 and Ri >= 5:
        pygame.draw.circle(surf, shade(base, 1.0), (int(sx + lx * R * 0.42), int(sy + ly * R * 0.42)),
                           max(1, int(R * 0.30)))


def ball_at(surf, cam, j, r, base):
    p = j[1]
    draw_ball(surf, cam, p[0], p[1], r * p[2], base)


def limb(surf, cam, ja, jb, ra, rb, base, vref, ball, n, cap=True):
    """İki eklem arasında konik prizma (kol/bacak/ayak). ja/jb = (dünya, ekran)."""
    a, pa = ja
    b, pb = jb
    q = QUAL[0]
    xa, ya, sa = pa[0], pa[1], pa[2]
    xb, yb, sb = pb[0], pb[1], pb[2]
    if q == 0:
        wd = int(ra * sa + rb * sb)
        A = (int(xa), int(ya))
        B = (int(xb), int(yb))
        pygame.draw.line(surf, OUTLINE, A, B, wd + 5)
        pygame.draw.line(surf, shade(base, 0.2), A, B, max(1, wd))
        if ball:
            draw_ball(surf, cam, xb, yb, ball[0] * sb, ball[1])
        return
    ux = b[0] - a[0]
    uy = b[1] - a[1]
    uz = b[2] - a[2]
    ln = math.sqrt(ux * ux + uy * uy + uz * uz)
    if ln < 0.5:
        if ball:
            draw_ball(surf, cam, xb, yb, ball[0] * sb, ball[1])
        return
    inv = 1.0 / ln
    ux *= inv
    uy *= inv
    uz *= inv
    d = vref[0] * ux + vref[1] * uy + vref[2] * uz
    vx = vref[0] - d * ux
    vy = vref[1] - d * uy
    vz = vref[2] - d * uz
    vl = vx * vx + vy * vy + vz * vz
    if vl < 0.05:
        d = -uy
        vx = -d * ux
        vy = -1.0 - d * uy
        vz = -d * uz
        vl = vx * vx + vy * vy + vz * vz
        if vl < 0.05:
            d = ux
            vx = 1.0 - d * ux
            vy = -d * uy
            vz = -d * uz
            vl = vx * vx + vy * vy + vz * vz
    vl = 1.0 / math.sqrt(vl)
    vx *= vl
    vy *= vl
    vz *= vl
    wx = uy * vz - uz * vy
    wy = uz * vx - ux * vz
    wz = ux * vy - uy * vx
    nn = n if q >= 2 else (4 if n >= 6 else n)
    cs, sn, cm, sm = TRI[nn]
    rvf = RV[nn]
    vc = cam.rot(vx, vy, vz)
    wc = cam.rot(wx, wy, wz)
    L = cam.L
    dv = vc[0] * L[0] + vc[1] * L[1] + vc[2] * L[2]
    dw = wc[0] * L[0] + wc[1] * L[1] + wc[2] * L[2]
    tl = (ra - rb) / ln
    tz = tI = 0.0
    nrm = 1.0
    if tl > 0.03 or tl < -0.03:
        uc = cam.rot(ux, uy, uz)
        tz = tl * uc[2]
        tI = tl * (uc[0] * L[0] + uc[1] * L[1] + uc[2] * L[2])
        nrm = 1.0 / math.sqrt(1.0 + tl * tl)
    ka = ra * rvf * sa
    kb = rb * rvf * sb
    A = []
    B = []
    for i in range(nn):
        ox = cs[i] * vc[0] + sn[i] * wc[0]
        oy = cs[i] * vc[1] + sn[i] * wc[1]
        A.append((int(xa + ka * ox), int(ya + ka * oy)))
        B.append((int(xb + kb * ox), int(yb + kb * oy)))
    pygame.draw.line(surf, OUTLINE, (int(xa), int(ya)), (int(xb), int(yb)),
                     int(ka + kb) + 4)
    if cap:
        pygame.draw.circle(surf, OUTLINE, (int(xa), int(ya)), int(ka) + 2)
        pygame.draw.circle(surf, shade(base, 0.0), (int(xa), int(ya)), max(1, int(ra * sa)))
    for i in range(nn):
        nz = cm[i] * vc[2] + sm[i] * wc[2] + tz
        if nz >= 0.04:
            continue
        I = (cm[i] * dv + sm[i] * dw + tI) * nrm
        j = i + 1 if i + 1 < nn else 0
        pygame.draw.polygon(surf, shade(base, I), (A[i], A[j], B[j], B[i]))
    if ball:
        draw_ball(surf, cam, xb, yb, ball[0] * sb, ball[1])


def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo = []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    up = []
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]


def _unit_perp(v, u):
    d = v[0] * u[0] + v[1] * u[1] + v[2] * u[2]
    x = v[0] - d * u[0]
    y = v[1] - d * u[1]
    z = v[2] - d * u[2]
    l = math.sqrt(x * x + y * y + z * z)
    if l < 1e-6:
        return (0.0, 0.0, 1.0)
    return (x / l, y / l, z / l)


def loft(surf, cam, ja, jb, fv, lv, rf1, rl1, rf2, rl2, base, outline, n):
    """Eliptik kesitli gövde: iki halka arasındaki çok yüzlü kütle."""
    a, pa = ja
    b, pb = jb
    ux = b[0] - a[0]
    uy = b[1] - a[1]
    uz = b[2] - a[2]
    ln = math.sqrt(ux * ux + uy * uy + uz * uz)
    if ln < 0.5:
        return
    u = (ux / ln, uy / ln, uz / ln)
    f3 = _unit_perp(fv, u)
    l3 = _unit_perp(lv, u)
    fc = cam.rot(f3[0], f3[1], f3[2])
    lc = cam.rot(l3[0], l3[1], l3[2])
    uc = cam.rot(u[0], u[1], u[2])
    q = QUAL[0]
    nn = n if q >= 2 else (6 if q == 1 else 4)
    cs, sn, cm, sm = TRI[nn]
    rvf = RV[nn]
    s1 = pa[2]
    s2 = pb[2]
    r1 = []
    r2 = []
    for i in range(nn):
        c_ = cs[i] * rvf
        s_ = sn[i] * rvf
        r1.append((int(pa[0] + s1 * (c_ * rf1 * fc[0] + s_ * rl1 * lc[0])),
                   int(pa[1] + s1 * (c_ * rf1 * fc[1] + s_ * rl1 * lc[1]))))
        r2.append((int(pb[0] + s2 * (c_ * rf2 * fc[0] + s_ * rl2 * lc[0])),
                   int(pb[1] + s2 * (c_ * rf2 * fc[1] + s_ * rl2 * lc[1]))))
    if outline:
        h = hull(r1 + r2)
        if len(h) >= 3:
            pygame.draw.polygon(surf, shade(base, 0.0), h)
            pygame.draw.polygon(surf, OUTLINE, h, 5 if q else 4)
    if q == 0:
        return
    L = cam.L
    dfl = fc[0] * L[0] + fc[1] * L[1] + fc[2] * L[2]
    dll = lc[0] * L[0] + lc[1] * L[1] + lc[2] * L[2]
    rfm = (rf1 + rf2) * 0.5
    rlm = (rl1 + rl2) * 0.5
    tl = ((rl2 - rl1) / ln)
    tz = tl * uc[2]
    tI = tl * (uc[0] * L[0] + uc[1] * L[1] + uc[2] * L[2])
    if uc[2] > 0.02:            # alt kapak görünür
        pygame.draw.polygon(surf, shade(base, -(uc[0] * L[0] + uc[1] * L[1] + uc[2] * L[2])), r1)
    for i in range(nn):
        cmv = cm[i] / rfm
        smv = sm[i] / rlm
        nl = math.sqrt(cmv * cmv + smv * smv)
        nz = (cmv * fc[2] + smv * lc[2]) / nl + tz
        if nz >= 0.04:
            continue
        I = (cmv * dfl + smv * dll) / nl + tI
        j = i + 1 if i + 1 < nn else 0
        pygame.draw.polygon(surf, shade(base, I), (r1[i], r1[j], r2[j], r2[i]))
    if uc[2] < -0.02:           # üst kapak (omuzlar) görünür
        pygame.draw.polygon(surf, shade(base, uc[0] * L[0] + uc[1] * L[1] + uc[2] * L[2]), r2)


_shd3 = {}


def draw_shadow(surf, cam, x, gy, sc, air=0.0, sxy=None):
    """Zeminde yumuşak gölge. sxy verilirse doğrudan ekran konumuna çizer (menü/seçim)."""
    if sxy is None:
        sx, sy, s, _ = cam.proj(x, gy, 0.0)
    else:
        sx, sy = sxy
        s = cam.f / (cam.D + 90.0 * cam.sp)
    w = int(104 * sc * s * (1.0 - 0.35 * air)) // 6 * 6
    if w < 12:
        return
    h = max(8, int(w * clamp(0.16 + cam.sp * 1.6, 0.2, 0.34))) // 2 * 2
    key = (w, h)
    img = _shd3.get(key)
    if img is None:
        if len(_shd3) > 60:
            _shd3.clear()
        img = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.ellipse(img, (0, 0, 0, 105), (0, 0, w, h))
        _shd3[key] = img
    surf.blit(img, (int(sx - w // 2), int(sy - h // 2)))


# ----------------------------------------------------------------------------
# YAZI (Türkçe karakter desteği kontrolü + önbellek)
# ----------------------------------------------------------------------------
TRANSLIT = {ord(a): ord(b) for a, b in zip(u"şŞğĞıİöÖüÜçÇ", u"sSgGiIoOuUcC")}
FONT_FILE = None
TR_OK = True
_fonts = {}
_texts = {}

# ----------------------------------------------------------------------------
# DİL (Türkçe / English / Русский) + AYAR DOSYASI
# ----------------------------------------------------------------------------
LANGS = ("tr", "en", "ru")
LANG = "tr"
CY_OK = True

STR = {
    "mana_low": ("MANA YETERSİZ", "NOT ENOUGH MANA", "НЕТ МАНЫ"),
    "round": ("RAUND %d", "ROUND %d", "РАУНД %d"),
    "time_up": ("SÜRE BİTTİ", "TIME UP", "ВРЕМЯ ВЫШЛО"),
    "fight": ("DÖVÜŞ!", "FIGHT!", "БОЙ!"),
    "combo": ("%d VURUŞ!", "%d HIT COMBO!", "КОМБО %d!"),
    "t1": ("SOKAK", "STREET", "УЛИЧНЫЕ"),
    "t2": ("DÖVÜŞÇÜLERİ", "FIGHTERS", "БОЙЦЫ"),
    "play": ("SAVAŞ", "FIGHT", "В БОЙ"),
    "how": ("NASIL OYNANIR", "HOW TO PLAY", "КАК ИГРАТЬ"),
    "settings": ("AYARLAR", "SETTINGS", "НАСТРОЙКИ"),
    "quit": ("ÇIKIŞ", "QUIT", "ВЫХОД"),
    "ok": ("TAMAM", "OK", "ОК"),
    "back": ("GERİ", "BACK", "НАЗАД"),
    "language": ("DİL", "LANGUAGE", "ЯЗЫК"),
    "transp": ("TUŞ ŞEFFAFLIĞI", "BUTTON TRANSPARENCY", "ПРОЗРАЧНОСТЬ КНОПОК"),
    "select": ("KARAKTER SEÇ", "SELECT FIGHTER", "ВЫБОР БОЙЦА"),
    "spell": ("BÜYÜ: %s  (mana %d)", "SPELL: %s  (mana %d)", "МАГИЯ: %s  (мана %d)"),
    "stats": ("Can %d   Hız %d", "Health %d   Speed %d", "Здоровье %d   Скорость %d"),
    "diff": ("ZORLUK: ", "DIFFICULTY: ", "СЛОЖНОСТЬ: "),
    "start": ("BAŞLA!", "START!", "СТАРТ!"),
    "paused": ("DURAKLATILDI", "PAUSED", "ПАУЗА"),
    "resume": ("DEVAM", "RESUME", "ПРОДОЛЖИТЬ"),
    "menu": ("ANA MENÜ", "MAIN MENU", "ГЛАВНОЕ МЕНЮ"),
    "won": ("KAZANDIN!", "YOU WIN!", "ПОБЕДА!"),
    "winmsg": ("%s zafer kazandı", "%s is victorious", "%s побеждает"),
    "lost": ("KAYBETTİN", "YOU LOSE", "ПОРАЖЕНИЕ"),
    "retry": ("Bir daha dene!", "Try again!", "Попробуй ещё!"),
    "again": ("TEKRAR", "REMATCH", "ЕЩЁ РАЗ"),
    "toselect": ("KARAKTER SEÇ", "SELECT FIGHTER", "ВЫБОР БОЙЦА"),
    "rot1": ("Telefonu YATAY çevirin", "Rotate your phone to LANDSCAPE",
             "Поверните телефон ГОРИЗОНТАЛЬНО"),
    "rot2": ("(Pydroid ayarlarından ekran yönünü yatay yapın)",
             "(Set the screen orientation to landscape in Pydroid)",
             "(Включите горизонтальную ориентацию в настройках Pydroid)"),
    "lbl_LP": ("KY", "LP", "ЛР"),
    "lbl_HP": ("BY", "HP", "ТР"),
    "lbl_LK": ("KT", "LK", "ЛН"),
    "lbl_HK": ("BT", "HK", "ТН"),
    "lbl_SPELL": ("BÜYÜ", "SPELL", "МАГИЯ"),
    "how0": ("SOL TARAF: yön tuşları (rakipten UZAĞA basılı tutarsan BLOK yaparsın)",
             "LEFT SIDE: direction pad (hold AWAY from the enemy to BLOCK)",
             "СЛЕВА: стрелки (удерживай ОТ врага, чтобы поставить БЛОК)"),
    "how1": ("YUKARI = zıpla     AŞAĞI = çömel (yüksek yumruklardan kaçar)",
             "UP = jump     DOWN = crouch (dodges high punches)",
             "ВВЕРХ = прыжок     ВНИЗ = присесть (уклон от верхних ударов)"),
    "how2": ("SAĞ TARAF:  KY = Küçük Yumruk     BY = Büyük Yumruk",
             "RIGHT SIDE:  LP = Light Punch     HP = Heavy Punch",
             "СПРАВА:  ЛР = лёгкий удар рукой     ТР = тяжёлый удар рукой"),
    "how3": ("KT = Küçük Tekme     BT = Büyük Tekme",
             "LK = Light Kick     HK = Heavy Kick",
             "ЛН = лёгкий удар ногой     ТН = тяжёлый удар ногой"),
    "how4": ("BÜYÜ: vuruş tuşlarından HERHANGİ İKİSİNE AYNI ANDA bas!",
             "SPELL: press ANY TWO attack buttons AT THE SAME TIME!",
             "МАГИЯ: нажми ЛЮБЫЕ ДВЕ кнопки атаки ОДНОВРЕМЕННО!"),
    "how5": ("Büyü için mana gerekir (mavi çubuk, beyaz çizgi = gereken mana).",
             "Spells need mana (blue bar, white line = required mana).",
             "Для магии нужна мана (синяя шкала, белая черта = нужное количество)."),
    "how6": ("Mana zamanla, vurdukça ve vuruldukça dolar.",
             "Mana refills over time, when you hit and when you get hit.",
             "Мана восстанавливается со временем, при ударах и при получении урона."),
    "how7": ("Vuruşu zincirleyebilirsin: isabetten hemen sonra yeni tuşa bas.",
             "Chain combos: press a new button right after a hit lands.",
             "Делай комбо: жми новую кнопку сразу после попадания."),
    "weather": ("HAVA OLAYLARI", "WEATHER", "ПОГОДА"),
    "on": ("AÇIK", "ON", "ВКЛ"),
    "off": ("KAPALI", "OFF", "ВЫКЛ"),
    "gfx": ("GRAFİK", "GRAPHICS", "ГРАФИКА"),
    "g0": ("OTOMATİK", "AUTO", "АВТО"),
    "g1": ("YÜKSEK", "HIGH", "ВЫСОКАЯ"),
    "g2": ("ORTA", "MEDIUM", "СРЕДНЯЯ"),
    "g3": ("DÜŞÜK", "LOW", "НИЗКАЯ"),
    "music": ("MÜZİK", "MUSIC", "МУЗЫКА"),
    "how8": ("Önce 2 raund kazanan maçı alır. Süre 60 sn.",
             "First to win 2 rounds takes the match. 60 sec per round.",
             "Побеждает тот, кто первым выиграет 2 раунда. 60 сек на раунд."),
    "how9": ("9 dövüşçüyü sırayla yen. Sonunda 4 kollu FİNAL BOSS seni bekliyor!",
             "Beat the 9 fighters in a row. The 4-armed FINAL BOSS waits at the end!",
             "Победи 9 бойцов подряд. В конце ждёт четырёхрукий ФИНАЛЬНЫЙ БОСС!"),
    "mwins": ("KAZANILAN MAÇ", "MATCHES WON", "ПОБЕД"),
    "boss": ("FİNAL BOSS!", "FINAL BOSS!", "ФИНАЛЬНЫЙ БОСС!"),
    "tour": ("DÜNYA TURU", "WORLD TOUR", "МИРОВОЕ ТУРНЕ"),
    "nextinfo": ("SIRADAKİ RAKİP: %s  (%d/%d)", "NEXT OPPONENT: %s  (%d/%d)",
                 "СЛЕДУЮЩИЙ СОПЕРНИК: %s  (%d/%d)"),
    "nextboss": ("SIRADAKİ RAKİP: FİNAL BOSS!", "NEXT OPPONENT: FINAL BOSS!",
                 "СЛЕДУЮЩИЙ СОПЕРНИК: ФИНАЛЬНЫЙ БОСС!"),
    "champ": ("ŞAMPİYON!", "CHAMPION!", "ЧЕМПИОН!"),
    "champmsg": ("10 rakibi de yendin, oyunu bitirdin!",
                 "You beat all 10 opponents. Game complete!",
                 "Ты победил всех 10 соперников. Игра пройдена!"),
}

LEVELS_T = (("KOLAY", "NORMAL", "ZOR"),
            ("EASY", "NORMAL", "HARD"),
            ("ЛЕГКО", "НОРМА", "СЛОЖНО"))

SPELL_DESC = dict(
    fire=("İleri doğru hızlı bir ateş topu fırlatır.",
          "Hurls a fast fireball straight ahead.",
          "Запускает быстрый огненный шар вперёд."),
    ice=("Rakibi donduran buz kristali yollar.",
         "Sends an ice crystal that freezes the enemy.",
         "Посылает ледяной кристалл, замораживающий врага."),
    bolt=("Rakibin durduğu yere gökten yıldırım düşürür.",
          "Calls lightning down on the enemy's position.",
          "Обрушивает молнию на место, где стоит враг."),
    spin=("Dönerek ileri atılır, çok vuruşlu saldırı.",
          "Spins forward in a multi-hit rush.",
          "Вращаясь, бросается вперёд — серия ударов."),
    orb=("Düşmana doğru bir enerji küresi gönderir.",
         "Fires an energy orb at the enemy.",
         "Пускает во врага энергетический шар."),
)


def set_lang(code):
    global LANG
    if code in LANGS:
        LANG = code


def li():
    i = LANGS.index(LANG)
    if i == 2 and not CY_OK:
        i = 1
    return i


def tr3(t):
    return t[li()]


def T(key, *a):
    s = STR[key][li()]
    return (s % a) if a else s


try:
    _BASE = os.path.dirname(os.path.abspath(__file__))
except Exception:
    _BASE = os.getcwd()
CFG_PATH = os.path.join(os.environ.get("ANDROID_PRIVATE") or _BASE, "sokak_ayar.json")


def load_cfg():
    try:
        with open(CFG_PATH, "r") as fh:
            d = json.load(fh)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def save_cfg(d):
    try:
        with open(CFG_PATH, "w") as fh:
            json.dump(d, fh)
    except Exception:
        pass


def init_fonts():
    global FONT_FILE, TR_OK, CY_OK
    cands = [
        "/system/fonts/Roboto-Bold.ttf", "/system/fonts/Roboto-Regular.ttf",
        "/system/fonts/DroidSans-Bold.ttf", "/system/fonts/DroidSans.ttf",
        "/system/fonts/NotoSans-Bold.ttf", "/system/fonts/NotoSans-Regular.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        "C:/Windows/Fonts/arialbd.ttf",
    ]
    for p in cands:
        if os.path.exists(p):
            try:
                pygame.font.Font(p, 20)
                FONT_FILE = p
                break
            except Exception:
                pass
    try:
        m = get_font(24).metrics(u"şğıİöüçŞĞ")
        TR_OK = all(x is not None for x in m)
    except Exception:
        TR_OK = False
    try:
        m = get_font(24).metrics(u"АБВГабвг")
        CY_OK = all(x is not None for x in m)
    except Exception:
        CY_OK = False


def get_font(size):
    f = _fonts.get(size)
    if f is None:
        f = pygame.font.Font(FONT_FILE, size)
        _fonts[size] = f
    return f


def text(surf, s, size, color, x, y, anchor="c", shadow=True):
    if not TR_OK:
        s = s.translate(TRANSLIT)
    key = (s, size, color, shadow)
    img = _texts.get(key)
    if img is None:
        f = get_font(size)
        base = f.render(s, True, color)
        if shadow:
            sh = f.render(s, True, (0, 0, 0))
            w, h = base.get_size()
            img = pygame.Surface((w + 3, h + 3), pygame.SRCALPHA)
            img.blit(sh, (3, 3))
            img.blit(base, (0, 0))
        else:
            img = base
        if len(_texts) > 500:
            _texts.clear()
        _texts[key] = img
    w, h = img.get_size()
    if anchor == "c":
        pos = (x - w // 2, y - h // 2)
    elif anchor == "l":
        pos = (x, y - h // 2)
    else:
        pos = (x - w, y - h // 2)
    surf.blit(img, (int(pos[0]), int(pos[1])))
    return w


def text_w(s, size, shadow=True):
    if not TR_OK:
        s = s.translate(TRANSLIT)
    return get_font(size).size(s)[0] + (3 if shadow else 0)


# ----------------------------------------------------------------------------
# SES VE MÜZİK (dosyasız, kodla üretilir; olmazsa oyun sessiz çalışır)
#   İstersen kendi dosyalarını kullanabilirsin (oyunun yanındaki klasörler):
#     muzik/menu.ogg, muzik/blaze.ogg, muzik/frost.ogg ... muzik/vorex.ogg  (.ogg/.mp3/.wav)
#     ses/punch_l.wav, ses/punch_h.wav, ses/kick_l.wav, ses/kick_h.wav, ses/ko.wav ...
# ----------------------------------------------------------------------------
SR = 22050
SND = {}
CH = [1]                    # hoparlör kanal sayısı (bazı telefonlar stereo açar)
_HERE = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()


def _pcm(samples, gain=1.0):
    """-1..1 arası örnekleri 16 bit sese çevirir."""
    a = array.array("h", [int(32000 * (1.0 if v * gain > 1.0 else (-1.0 if v * gain < -1.0 else v * gain)))
                          for v in samples])
    if CH[0] == 2:
        b = array.array("h", bytes(len(a) * 4))
        b[0::2] = a
        b[1::2] = a
        a = b
    return a.tobytes()


def _tone(f0, f1, dur, vol=0.35, noise=0.0, square=False):
    n = int(SR * dur)
    out = []
    ph = 0.0
    for i in range(n):
        k = i / float(n)
        ph += 2 * math.pi * (f0 + (f1 - f0) * k) / SR
        v = math.sin(ph)
        if square:
            v = 1.0 if v > 0 else -1.0
        if noise:
            v = v * (1 - noise) + random.uniform(-1, 1) * noise
        out.append(v * (1 - k) ** 1.6 * vol)
    return out


def _impact(dur, f0, f1, thump, smack, bright, crack=0.0):
    """Vuruş sesi: pes gövde darbesi + süzülmüş gürültü (şaplama) + kısa çıtırtı."""
    n = int(SR * dur)
    out = []
    ph = 0.0
    low = 0.0
    for i in range(n):
        t = i / float(SR)
        ph += 2 * math.pi * (f1 + (f0 - f1) * math.exp(-t * 38)) / SR
        nz = random.uniform(-1, 1)
        low += (nz - low) * bright
        v = (math.sin(ph) * thump * math.exp(-t * 4.5 / dur)
             + low * smack * math.exp(-t * 11 / dur))
        if t < 0.006:
            v += nz * crack
        v *= min(1.0, i / 30.0) * min(1.0, (n - i) / 200.0)
        out.append(math.tanh(v * 1.7))
    return out


def _grunt(f0, dur):
    """Darbe alan dövüşçünün kısa 'ıh!' sesi."""
    n = int(SR * dur)
    out = []
    ph = 0.0
    for i in range(n):
        k = i / float(n)
        ph += 2 * math.pi * f0 * (1.0 - 0.35 * k) / SR
        v = (math.sin(ph) + 0.6 * math.sin(2 * ph) + 0.5 * math.sin(4 * ph)
             + 0.35 * math.sin(5 * ph) + random.uniform(-0.25, 0.25))
        out.append(v * 0.3 * min(1.0, k * 12) * (1 - k) ** 1.4)
    return out


def _file_in(folder, name):
    for ext in (".ogg", ".wav", ".mp3"):
        p = os.path.join(_HERE, folder, name + ext)
        if os.path.exists(p):
            return p
    return None


def init_sound():
    try:
        init = pygame.mixer.get_init()
        CH[0] = 2 if (init and init[2] >= 2) else 1
        pygame.mixer.set_num_channels(16)
        pygame.mixer.set_reserved(1)          # 0. kanal müziğe ayrılır
    except Exception:
        pass

    def add(name, make, variants=1):
        try:
            path = _file_in("ses", name)
            if path:
                SND[name] = [pygame.mixer.Sound(path)]
            else:
                SND[name] = [pygame.mixer.Sound(buffer=_pcm(make())) for _ in range(variants)]
        except Exception:
            pass

    add("punch_l", lambda: _impact(0.10, 260, 110, 0.45, 0.9, random.uniform(0.35, 0.5), 0.5), 3)
    add("punch_h", lambda: _impact(0.22, 190, 55, 0.95, 0.9, random.uniform(0.22, 0.32), 0.7), 3)
    add("kick_l", lambda: _impact(0.14, 170, 70, 0.8, 0.8, random.uniform(0.14, 0.2), 0.3), 3)
    add("kick_h", lambda: _impact(0.30, 140, 38, 1.2, 0.85, random.uniform(0.12, 0.18), 0.6), 3)
    add("spinhit", lambda: _impact(0.09, 320, 140, 0.4, 0.8, 0.55, 0.4), 3)
    add("magichit", lambda: [a + b for a, b in zip(_impact(0.26, 200, 50, 0.8, 0.7, 0.5, 0.5),
                                                   _tone(900, 150, 0.26, 0.3, 0.2))], 2)
    add("grunt", lambda: _grunt(random.uniform(120, 190), 0.17), 4)
    add("whoosh", lambda: _tone(500, 200, 0.08, 0.14, 0.85), 3)
    add("block", lambda: _impact(0.09, 620, 420, 0.7, 0.4, 0.8, 0.4), 2)
    add("fire", lambda: _tone(180, 500, 0.35, 0.35, 0.4))
    add("ice", lambda: _tone(1200, 600, 0.35, 0.25, 0.1))
    add("bolt", lambda: _tone(900, 80, 0.4, 0.5, 0.7))
    add("spin", lambda: _tone(250, 420, 0.4, 0.3, 0.3, True))
    add("ko", lambda: [a * 0.8 + b * 0.6 for a, b in zip(_impact(0.8, 150, 30, 1.2, 0.8, 0.2, 0.8),
                                                         _tone(300, 40, 0.8, 0.7, 0.2))])
    add("ui", lambda: _tone(660, 880, 0.08, 0.3, 0, True))
    add("round", lambda: _tone(440, 660, 0.25, 0.35, 0, True))
    add("orb", lambda: _tone(400, 760, 0.25, 0.3, 0.3))


def sfx(name):
    s = SND.get(name)
    if s:
        try:
            random.choice(s).play()
        except Exception:
            pass


# ----------------------------------------------------------------------------
# MÜZİK: her ülke/sahne için ayrı döngü. Notalar metin olarak yazılır:
#   "E5" = nota, "E5:2" = 2 adım uzun, "-" = sus. 1 adım = sekizlik nota.
#   Halk ezgileri (anonim): La Cucaracha, Korobeiniki, Yankee Doodle, Mo Li Hua,
#   Sakura Sakura. Boss: Grieg "Dağ Kralının Sarayında" (kamu malı). Diğerleri özgün.
# ----------------------------------------------------------------------------
_SEMI = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)


def _freq(note):
    s = _SEMI[note[0]]
    rest = note[1:]
    if rest[0] in "#b":
        s += 1 if rest[0] == "#" else -1
        rest = rest[1:]
    return 440.0 * 2 ** ((s - 9) / 12.0 + int(rest) - 4)


def _seq(line):
    out = []
    for tok in line.split():
        p = tok.split(":")
        out.append((None if p[0] == "-" else p[0], int(p[1]) if len(p) > 1 else 1))
    return out


# bpm, çalgı, davul kalıbı (k=bas davul, s=trampet, h=zil), bas kökleri (8 adımda bir), ezgi
SONGS = {
    "menu": (132, "brass", "khshkhsk", "A2 A2 F2 G2",
             "A4 - A4 C5 E5:2 D5 C5 D5:2 C5 B4 C5:2 A4:2 "
             "F4 - F4 A4 C5:2 B4 A4 B4 C5 D5 E5 D5:4"),
    "blaze": (150, "brass", "k.hsk.hs", "F2 F2 C3 F2 C3 C3 C3 F2",
              "C4 C4 C4 F4:2 A4:3 C4 C4 C4 F4:2 A4:3 F4:2 F4 E4 E4 D4 D4 C4:5 - - - "
              "C4 C4 C4 E4:2 G4:3 C4 C4 C4 E4:2 G4:3 C5 D5 C5 A#4 A4 G4 F4:6 - -"),
    "frost": (144, "square", "khshkhsh", "E2 A2 E2 A2 D2 C2 E2 A2",
              "E5:2 B4 C5 D5:2 C5 B4 A4:2 A4 C5 E5:2 D5 C5 B4:3 C5 D5:2 E5:2 C5:2 A4:2 A4:4 "
              "- D5:2 F5 A5:2 G5 F5 E5:3 C5 E5:2 D5 C5 B4:2 B4 C5 D5:2 E5:2 C5:2 A4:2 A4:2 - -"),
    "volt": (138, "square", "k.s.kks.", "C2 G2 C2 G2 C2 F2 G2 C2",
             "C5 C5 D5 E5 C5 E5 D5 G4 C5 C5 D5 E5 C5:2 B4:2 "
             "C5 C5 D5 E5 F5 E5 D5 C5 B4 G4 A4 B4 C5:2 C5:2"),
    "typhoon": (170, "reed", "k.s.k.shs", "D2 D2 G2 D2",
                "D5 D#5 F#5 G5 A5:2 G5 F#5 D#5:2 F#5 D#5 D5:4 "
                "A5 A#5 A5 G5 F#5:2 G5 A5 G5 F#5 D#5 F#5 D5:4"),
    "shadow": (112, "pluck", "k...s..h", "C2 C2 A2 G2 F2 G2 C2 C2",
               "E5 E5 G5 A5 C6 C6 A5 G5 G5 A5 G5:4 - E5 E5 G5 A5 C6 C6 A5 G5 G5 A5 G5:4 - "
               "G5:2 G5:2 G5:2 E5 G5 A5:2 A5:2 G5:4 E5:2 D5 E5 G5:2 E5 D5 C5:2 C5 D5 C5:4"),
    "venom": (108, "pluck", "khhskkhs", "D2 G2 C3 A2",
              "A4 D5 - D5 F5 E5 - D5 - B4 D5 - G5:2 F5 E5 "
              "- E5 G5 - E5 C5 - D5 C#5 E5 - A4 C#5:2 A4:2"),
    "rocky": (96, "reed", "k..ks.h.", "E2 E2 D2 A2",
              "E4:3 E4 G4:2 A4:2 B4:4 A4 G4 E4:2 D4:3 D4 F#4:2 A4:2 G4:2 F#4:2 E4:4"),
    "ronin": (116, "pluck", "k.....s.", "A2 A2 A2 E2 A2 A2 D2 E2",
              "A4:2 A4:2 B4:4 A4:2 A4:2 B4:4 A4:2 B4:2 C5:2 B4:2 A4:2 B4 A4 F4:4 "
              "E4:2 C4:2 E4:2 F4:2 E4:2 E4 C4 B3:4"),
    "nova": (124, "reed", "k.hks.hh", "D2 D2 D2 A2",
             "D5:2 D#5 F#5 G5 F#5 D#5 D5 A4:2 A#4 C5 D5:4 "
             "F#5 G5 A5:2 A#5 A5 G5 F#5 G5 F#5 D#5 F#5 D5:4"),
    "phoenix": (110, "reed", "k.hskhs.", "E2 E2 A2 E2",
                "E5:2 F5 G#5 A5:2 G#5 F5 E5 F5 E5 D5 C5:2 B4:2 "
                "B4 C5 D5 E5 F5:2 E5 D5 C5 D5 C5 B4 G#4 A#4 E4:2"),
    "vorex": (160, "brass", "kskskskk", "B1 B1 B1 F#2",
              "B3 C#4 D4 E4 F#4 D4 F#4:2 F4 C#4 F4:2 E4 C4 E4:2 "
              "B3 C#4 D4 E4 F#4 D4 F#4 B4 A4 F#4 D4 F#4 A4:4"),
}


def _voice(kind, f, n):
    """Tek nota: çalgı tınısına göre örnek listesi."""
    out = [0.0] * n
    w = 2 * math.pi * f / SR
    sin = math.sin
    for i in range(n):
        p = w * i
        t = i / float(SR)
        if kind == "square":
            v = (0.55 if sin(p) > 0 else -0.55)
            e = 1.0 - 0.5 * i / n
        elif kind == "pluck":
            v = sin(p) + 0.45 * sin(2 * p) + 0.2 * sin(3 * p)
            e = math.exp(-t * 6)
        elif kind == "reed":
            q = p + 0.05 * sin(2 * math.pi * 5.5 * t)
            v = 0.8 * sin(q) + 0.5 * sin(3 * q) + 0.25 * sin(5 * q)
            e = 0.85
        elif kind == "bass":
            v = sin(p) + 0.35 * sin(2 * p)
            e = math.exp(-t * 7)
        else:
            v = sin(p) + 0.6 * sin(2 * p) + 0.4 * sin(3 * p) + 0.2 * sin(4 * p)
            e = 0.75
        out[i] = v * e * min(1.0, i / 120.0) * min(1.0, (n - i) / 200.0)
    return out


def compose(key):
    """Bir şarkıyı döngü halinde örnek listesine çevirir."""
    bpm, inst, drums, roots, melody = SONGS[key]
    step = int(SR * 30.0 / bpm)
    notes = _seq(melody)
    total = sum(d for _, d in notes)
    bar = len(drums)
    total = ((total + bar - 1) // bar) * bar
    buf = [0.0] * (total * step)
    cache = {}

    def put(pos, data, vol):
        end = min(len(buf), pos + len(data))
        if end > pos:
            buf[pos:end] = [a + b * vol for a, b in zip(buf[pos:end], data)]

    def note(kind, name, steps):
        k = (kind, name, steps)
        if k not in cache:
            cache[k] = _voice(kind, _freq(name), int(step * steps * 0.94))
        return cache[k]

    pos = 0
    for name, d in notes:
        if name:
            put(pos * step, note(inst, name, d), 0.20)
        pos += d
    kit = dict(k=_impact(0.13, 150, 45, 1.0, 0.1, 0.2), s=_impact(0.11, 220, 160, 0.3, 0.9, 0.6),
               h=_impact(0.03, 5000, 4000, 0.0, 0.5, 0.95))
    rl = roots.split()
    for i in range(total):
        d = drums[i % bar]
        if d in kit:
            put(i * step, kit[d], 0.30)
        root = rl[(i // 8) % len(rl)]
        if i % 2 == 0:
            if i % 4 == 2:                  # bas: kök / beşli sırayla
                nm = root
                put(i * step, _voice("bass", _freq(nm) * 1.5, step * 2), 0.17)
            else:
                put(i * step, note("bass", root, 2), 0.24)
    return buf


class Music(object):
    """Parçaları arka planda hazırlar, 0. kanalda döngü halinde çalar."""

    def __init__(self):
        self.on = True
        self.want = None
        self.cur = None
        self.pcm = {}
        self.sounds = {}
        self.busy = False
        self.external = False
        self.vol = -1.0

    def _build(self, key):
        try:
            self.pcm[key] = _pcm(compose(key), 0.95)
        except Exception:
            self.pcm[key] = b""
        self.busy = False

    def _stop(self):
        try:
            pygame.mixer.Channel(0).stop()
            if self.external:
                pygame.mixer.music.stop()
        except Exception:
            pass
        self.external = False
        self.cur = None
        self.vol = -1.0

    def update(self, key, volume):
        """Her karede çağrılır."""
        if not pygame.mixer.get_init():
            return
        if not self.on:
            if self.cur is not None:
                self._stop()
            return
        try:
            if key != self.want:
                self.want = key
                self._stop()
            if self.cur != key:
                path = _file_in("muzik", key)
                if path:
                    pygame.mixer.music.load(path)
                    pygame.mixer.music.play(-1)
                    self.external = True
                    self.cur = key
                elif key in self.sounds or key in self.pcm:
                    if key not in self.sounds:
                        data = self.pcm.pop(key)
                        if not data:
                            return
                        self.sounds[key] = pygame.mixer.Sound(buffer=data)
                    pygame.mixer.Channel(0).play(self.sounds[key], loops=-1)
                    self.cur = key
                elif not self.busy:
                    self.busy = True
                    th = threading.Thread(target=self._build, args=(key,))
                    th.daemon = True
                    th.start()
            if self.cur == key and volume != self.vol:
                self.vol = volume
                if self.external:
                    pygame.mixer.music.set_volume(volume)
                else:
                    pygame.mixer.Channel(0).set_volume(volume)
        except Exception:
            pass


# ----------------------------------------------------------------------------
# KARAKTERLER VE VURUŞ TABLOSU
# ----------------------------------------------------------------------------
def mk(**k):
    d = dict(cost=40, startup=16, recover=18, speed=4.5, jump=1.0, hp=155, scale=1.0,
             band=None, style="short")
    d.update(k)
    return d


CHARS = [
    mk(id="blaze", name="BLAZE", title=("Ateş Ustası", "Fire Master", "Мастер огня"),
       spell="fire", spell_name=("ATEŞ TOPU", "FIREBALL", "ОГНЕННЫЙ ШАР"),
       speed=4.4, hp=160, color=(255, 120, 30), skin=(238, 188, 150), top=(205, 40, 40),
       pants=(240, 240, 240), belt=(30, 30, 30), glove=(205, 40, 40), shoe=(40, 40, 40),
       hair=(30, 22, 22), style="spiky", band=(255, 255, 255)),
    mk(id="frost", name="FROST", title=("Buz Kraliçesi", "Ice Queen", "Ледяная королева"),
       spell="ice", spell_name=("BUZ DALGASI", "ICE WAVE", "ЛЕДЯНАЯ ВОЛНА"),
       cost=45, startup=18, speed=4.8, jump=1.05, hp=150, scale=0.96,
       color=(110, 220, 255), skin=(245, 210, 180), top=(70, 150, 230), pants=(30, 50, 110),
       belt=(220, 240, 255), glove=(220, 240, 255), shoe=(220, 240, 255),
       hair=(70, 40, 100), style="pony"),
    mk(id="volt", name="VOLT", title=("Şimşek Avcısı", "Lightning Hunter", "Охотник за молниями"),
       spell="bolt", spell_name=("ŞİMŞEK", "LIGHTNING", "МОЛНИЯ"),
       cost=50, startup=14, recover=22, speed=4.6, jump=1.05, hp=152,
       color=(255, 235, 60), skin=(225, 170, 130), top=(245, 200, 30), pants=(35, 35, 45),
       belt=(245, 200, 30), glove=(35, 35, 45), shoe=(245, 200, 30),
       hair=(250, 230, 90), style="spiky"),
    mk(id="typhoon", name="TYPHOON", title=("Kasırga Pehlivanı", "Whirlwind Wrestler", "Борец-вихрь"),
       spell="spin", spell_name=("KASIRGA", "CYCLONE", "ЦИКЛОН"),
       cost=40, startup=0, recover=0, speed=4.0, jump=0.95, hp=175, scale=1.12,
       color=(110, 230, 120), skin=(200, 150, 110), top=(60, 150, 70), pants=(90, 60, 40),
       belt=(240, 200, 60), glove=(240, 200, 60), shoe=(60, 40, 30),
       hair=(20, 20, 20), style="bald"),
    mk(id="shadow", name="SHADOW", title=("Gece Ninjası", "Night Ninja", "Ночной ниндзя"),
       spell="orb", spell_name=("GÖLGE KÜRESİ", "SHADOW ORB", "ТЕНЕВОЙ ШАР"),
       desc=("Çok hızlı bir gölge küresi fırlatır.", "Fires a very fast shadow orb.",
             "Запускает очень быстрый теневой шар."),
       cost=35, startup=10, recover=14, speed=5.2, jump=1.1, hp=140, scale=0.98,
       odmg=14, ospd=14.0, okb=5, ostun=20, orad=16,
       color=(170, 90, 255), skin=(230, 190, 160), top=(45, 35, 80), pants=(25, 20, 45),
       belt=(170, 90, 255), glove=(25, 20, 45), shoe=(25, 20, 45),
       hair=(15, 10, 25), style="short", band=(170, 90, 255)),
    mk(id="venom", name="VENOM", title=("Zehirli Suikastçı", "Toxic Assassin", "Ядовитый убийца"),
       spell="orb", spell_name=("ZEHİR TOPU", "TOXIC BALL", "ЯДОВИТЫЙ ШАР"),
       desc=("Rakibi uzun süre sersemleten zehir topu.", "A toxic ball that stuns the enemy for longer.",
             "Ядовитый шар надолго оглушает врага."),
       speed=4.7, hp=150, odmg=11, ospd=9.0, okb=2, ostun=40, orad=20,
       color=(150, 255, 60), skin=(210, 175, 140), top=(70, 150, 40), pants=(40, 50, 30),
       belt=(150, 255, 60), glove=(60, 110, 30), shoe=(30, 40, 25),
       hair=(100, 230, 50), style="spiky"),
    mk(id="rocky", name="ROCKY", title=("Taş Titan", "Stone Titan", "Каменный титан"),
       spell="orb", spell_name=("KAYA", "BOULDER", "ВАЛУН"),
       desc=("Yavaş ama çok sert vuran dev bir kaya.", "A huge, slow boulder that hits very hard.",
             "Огромный медленный валун с мощным ударом."),
       cost=50, startup=20, recover=24, speed=3.6, jump=0.9, hp=190, scale=1.18,
       odmg=26, ospd=6.5, okb=9, ostun=30, oknock=True, orad=28,
       color=(200, 160, 100), skin=(185, 135, 100), top=(120, 100, 80), pants=(70, 60, 50),
       belt=(230, 200, 90), glove=(150, 130, 100), shoe=(50, 40, 30),
       hair=(60, 40, 30), style="bald"),
    mk(id="ronin", name="RONIN", title=("Gezgin Kılıç", "Wandering Blade", "Странствующий клинок"),
       spell="spin", spell_name=("KILIÇ FIRTINASI", "BLADE STORM", "ВИХРЬ КЛИНКОВ"),
       cost=45, startup=0, recover=0, speed=4.9, jump=1.0, hp=155,
       color=(210, 220, 240), skin=(232, 190, 150), top=(60, 70, 110), pants=(35, 35, 55),
       belt=(200, 40, 40), glove=(210, 220, 240), shoe=(30, 30, 40),
       hair=(20, 20, 25), style="short", band=(200, 40, 40)),
    mk(id="nova", name="NOVA", title=("Yıldız Büyücüsü", "Star Mage", "Звёздный маг"),
       spell="orb", spell_name=("YILDIZ PATLAMASI", "STAR BLAST", "ЗВЁЗДНЫЙ ВЗРЫВ"),
       desc=("Rakibi yere seren parlak bir yıldız.", "A bright star that knocks the enemy down.",
             "Яркая звезда, сбивающая врага с ног."),
       startup=12, recover=16, speed=4.9, jump=1.05, hp=145, scale=0.97,
       odmg=17, ospd=11.0, okb=8, ostun=24, oknock=True, orad=22,
       color=(255, 110, 200), skin=(240, 200, 170), top=(200, 70, 170), pants=(60, 30, 90),
       belt=(255, 215, 60), glove=(255, 215, 60), shoe=(255, 110, 200),
       hair=(255, 240, 120), style="pony"),
    mk(id="phoenix", name="PHOENIX", title=("Alev Dansçısı", "Flame Dancer", "Танцор пламени"),
       spell="fire", spell_name=("ALEV KANADI", "FIRE WING", "ОГНЕННОЕ КРЫЛО"),
       cost=38, startup=14, recover=16, speed=5.0, hp=148,
       color=(255, 170, 40), skin=(225, 170, 130), top=(255, 140, 30), pants=(130, 30, 20),
       belt=(255, 220, 80), glove=(255, 140, 30), shoe=(130, 30, 20),
       hair=(255, 100, 30), style="spiky"),
]

# --- FİNAL BOSS: seçim ekranında yok, 9 rakip yenilince 10. rakip olarak çıkar ----
# Enerjisi seçilebilen en canlı karakterden (190) biraz yüksek; 4 kollu yaratık.
BOSS = mk(id="vorex", name="VOREX", boss=True, arms=4, style="demon",
          title=("Dört Kollu Dehşet", "Four-Armed Terror", "Четырёхрукий ужас"),
          spell="orb", spell_name=("KIYAMET TOPU", "DOOM ORB", "ШАР ГИБЕЛИ"),
          cost=45, startup=14, recover=20, speed=4.2, jump=0.95, hp=220, scale=1.24,
          odmg=18, ospd=9.0, okb=8, ostun=26, oknock=True, orad=26,
          hbox=1.1, reach=1.12, torso=1.2,
          color=(255, 70, 90), skin=(178, 88, 158), top=(122, 36, 88), pants=(74, 48, 112),
          belt=(255, 205, 60), glove=(255, 205, 60), shoe=(34, 20, 40), hair=(0, 0, 0))
BOSS_IDX = -1           # kampanya sırasında Boss'un işareti
BOSS_THEME = 99         # Boss'a özel sahne numarası

RANGED = ("fire", "ice", "bolt", "orb")

# su: başlangıç, ac: aktif, rc: toparlanma (kare). y0/y1: ayağa göre vuruş yüksekliği
ATK = {
    "LP": dict(su=4, ac=3, rc=7, dmg=6, reach=66, y0=-128, y1=-106, stun=14, kb=3,
               kind="punch", heavy=False, knock=False),
    "HP": dict(su=9, ac=4, rc=15, dmg=12, reach=84, y0=-132, y1=-106, stun=20, kb=7,
               kind="punch", heavy=True, knock=False),
    "LK": dict(su=6, ac=4, rc=9, dmg=8, reach=78, y0=-80, y1=-22, stun=16, kb=4,
               kind="kick", heavy=False, knock=False),
    "HK": dict(su=12, ac=5, rc=19, dmg=15, reach=94, y0=-114, y1=-70, stun=24, kb=11,
               kind="kick", heavy=True, knock=True),
}

SPIN_LEN = 32


# ----------------------------------------------------------------------------
# MERMİ / YILDIRIM
# ----------------------------------------------------------------------------
class Proj(object):
    def __init__(self, owner, kind, x, y, vx, r, info):
        self.owner = owner
        self.kind = kind
        self.x = float(x)
        self.y = float(y)
        self.vx = vx
        self.r = r
        self.info = info
        self.t = 0
        self.dead = False
        self.zig = None
        self.col = None

    def box(self):
        if self.kind == "bolt":
            return (self.x - 34, 0, self.x + 34, GROUND + 6)
        return (self.x - self.r, self.y - self.r, self.x + self.r, self.y + self.r)


# ----------------------------------------------------------------------------
# DÖVÜŞÇÜ
# ----------------------------------------------------------------------------
class Fighter(object):
    def __init__(self, c, x, facing, idx):
        self.c = c
        self.idx = idx
        self.maxhp = c["hp"]
        self.reset(x, facing)

    def reset(self, x, facing):
        self.x = float(x)
        self.y = float(GROUND)
        self.vx = 0.0
        self.vy = 0.0
        self.facing = facing
        self.hp = self.maxhp
        self.trail = float(self.maxhp)
        self.mana = 50.0
        self.state = "idle"
        self.t = 0
        self.anim = 0
        self.atk = None
        self.atk_t = 0
        self.atk_crouch = False
        self.hit_done = False
        self.stun = 0
        self.frozen = 0
        self.inv = 0
        self.flash = 0
        self.combo = 0
        self.blocking = False
        self.lying = False
        self.cast_done = False
        self.mana_msg = 0

    # --- yardımcılar -------------------------------------------------------
    def on_ground(self):
        return self.y >= GROUND - 0.5 and self.vy >= 0

    def set_state(self, s):
        self.state = s
        self.t = 0
        if s in ("down", "ko"):
            self.lying = False

    def hurt(self):
        if self.state in ("down", "ko") and self.lying:
            h = 36
        elif self.state in ("crouch", "getup") or (self.state == "attack" and self.atk_crouch):
            h = H_CROUCH
        elif not self.on_ground():
            h = 128
        else:
            h = H_STAND
        k = self.c.get("hbox", 1.0)
        return (self.x - HURT_W * k, self.y - h * k, self.x + HURT_W * k, self.y)

    def melee_box(self):
        a = ATK[self.atk]
        y0, y1 = a["y0"], a["y1"]
        if self.atk_crouch:
            y0 += 42
            y1 = min(-4, y1 + 42)
        x0 = self.x + self.facing * 6
        x1 = self.x + self.facing * a["reach"] * self.c.get("reach", 1.0)
        return (min(x0, x1), self.y + y0, max(x0, x1), self.y + y1)

    def spin_box(self):
        return (self.x - 64, self.y - 118, self.x + 64, self.y - 8)

    # --- durum makinesi ----------------------------------------------------
    def landed(self, g):
        st = self.state
        if st in ("jump", "attack"):
            self.atk = None
            self.set_state("idle")
            self.vx = 0.0
        elif st in ("down", "ko"):
            self.vx *= 0.3
            self.t = 0
            self.lying = True
            g.dust(self.x, GROUND)

    def update(self, inp, opp, g):
        self.anim += 1
        self.t += 1
        self.blocking = False
        if self.flash > 0:
            self.flash -= 1
        if self.inv > 0:
            self.inv -= 1
        if self.mana_msg > 0:
            self.mana_msg -= 1
        c = self.c
        if g.phase == "fight" and self.state != "ko":
            self.mana = min(100.0, self.mana + 0.09)
        # yerçekimi
        if self.y < GROUND or self.vy < 0:
            self.vy += GRAV
            self.y += self.vy
            if self.y >= GROUND:
                self.y = float(GROUND)
                self.vy = 0.0
                self.landed(g)
        self.x = clamp(self.x + self.vx, PAD, g.VW - PAD)
        st = self.state

        if st == "frozen":
            self.vx = 0.0
            self.frozen -= 1
            if self.frozen <= 0:
                self.set_state("idle")
            return

        if st in ("idle", "walk", "crouch"):
            self.ground_control(inp, opp, g)
        elif st == "jump":
            if inp["attack"]:
                self.start_attack(inp["attack"], g)
        elif st == "attack":
            a = ATK[self.atk]
            self.atk_t += 1
            tot = a["su"] + a["ac"] + a["rc"]
            if inp["special"] and self.atk_t <= 10 and self.on_ground() and self.mana >= c["cost"]:
                self.atk = None
                self.start_cast(g)
                return
            if inp["attack"] and self.hit_done and self.atk_t >= a["su"] + a["ac"]:
                self.start_attack(inp["attack"], g, inp["down"] and self.on_ground())
                return
            if self.atk_t >= tot:
                self.atk = None
                self.set_state("jump" if not self.on_ground() else "idle")
        elif st == "cast":
            self.vx = 0.0
            if not self.cast_done and self.t >= c["startup"]:
                self.cast_done = True
                g.spawn_spell(self, opp)
            if self.t >= c["startup"] + c["recover"]:
                self.set_state("idle")
        elif st == "spin":
            if abs(opp.x - self.x) < 46:
                self.vx = 0.0
            else:
                self.vx = self.facing * 9.5
            if self.t >= SPIN_LEN:
                self.vx = 0.0
                self.set_state("idle")
        elif st == "hit":
            self.vx *= 0.82
            if self.t >= self.stun:
                self.set_state("idle")
                self.combo = 0
        elif st == "block":
            self.vx *= 0.8
            self.blocking = True
            if self.t >= self.stun:
                self.set_state("idle")
        elif st == "down":
            if self.on_ground():
                self.vx *= 0.8
                if self.lying and self.t >= 38:
                    self.lying = False
                    self.set_state("getup")
                    self.inv = 24
        elif st == "getup":
            self.vx = 0.0
            if self.t >= 14:
                self.set_state("idle")
                self.combo = 0
        elif st == "ko":
            self.vx *= 0.85
        elif st == "win":
            self.vx = 0.0

    def ground_control(self, inp, opp, g):
        self.facing = 1 if opp.x >= self.x else -1
        c = self.c
        m = inp["move"]
        if inp["special"]:
            if self.mana >= c["cost"]:
                self.start_cast(g)
                return
            elif self.mana_msg == 0:
                self.mana_msg = 40
                g.float_text(T("mana_low"), self.x, self.y - 170, (150, 190, 255))
        if inp["attack"]:
            self.start_attack(inp["attack"], g, inp["down"])
            return
        if inp["jump"]:
            self.vy = JUMP_V * c["jump"]
            self.vx = m * c["speed"] * 0.85
            self.set_state("jump")
            return
        if inp["down"]:
            if self.state != "crouch":
                self.set_state("crouch")
            self.vx = 0.0
            self.blocking = (m == -self.facing)
            return
        if m != 0:
            sp = c["speed"] * (0.75 if m == -self.facing else 1.0)
            self.vx = m * sp
            if self.state != "walk":
                self.set_state("walk")
            self.blocking = (m == -self.facing)
        else:
            self.vx = 0.0
            if self.state != "idle":
                self.set_state("idle")

    def start_attack(self, key, g, crouch=False):
        self.atk = key
        self.atk_t = 0
        self.hit_done = False
        self.atk_crouch = bool(crouch) and self.on_ground()
        if self.on_ground():
            self.vx = 0.0
        self.set_state("attack")
        sfx("whoosh")

    def start_cast(self, g):
        c = self.c
        self.mana -= c["cost"]
        self.cast_done = False
        self.vx = 0.0
        self.atk = None
        if c["spell"] == "spin":
            self.hit_done = False
            self.set_state("spin")
            self.vx = self.facing * 9.5
        else:
            self.set_state("cast")
        g.float_text(tr3(c["spell_name"]) + "!", self.x, self.y - 175, c["color"])
        sfx(c["spell"])
        g.cast_flash = 8
        g.cast_color = c["color"]

# ----------------------------------------------------------------------------
# BİLGİSAYAR RAKİP (yapay zekâ)
# ----------------------------------------------------------------------------
class AI(object):
    P = [dict(iv=30, blk=0.25, spl=0.30, agr=0.45),
         dict(iv=18, blk=0.50, spl=0.45, agr=0.65),
         dict(iv=9, blk=0.78, spl=0.65, agr=0.85)]

    def __init__(self, level):
        self.p = AI.P[int(clamp(level, 0, 2))]
        self.cd = random.randint(20, 50)
        self.act = None
        self.blockt = 0
        self.last_threat = False

    def think(self, me, opp, g):
        inp = dict(move=0, jump=False, down=False, attack=None, special=False)
        p = self.p
        if g.phase != "fight" or me.state in ("ko", "win", "frozen"):
            return inp
        d = opp.x - me.x
        ad = abs(d)
        tw = 1 if d > 0 else -1
        threat = opp.state in ("attack", "cast", "spin") and ad < 200
        proj = None
        for pr in g.projs:
            if pr.owner is me:
                continue
            if pr.kind == "bolt":
                if pr.t < 30 and abs(pr.x - me.x) < 60 and random.random() < 0.08 + p["agr"] * 0.1:
                    self.act = ("walk", random.choice((-1, 1)), 24)
            elif abs(pr.x - me.x) < 240 and pr.vx * (me.x - pr.x) > 0:
                proj = pr
        if threat or proj:
            if not self.last_threat:
                if random.random() < p["blk"]:
                    self.blockt = 24
                elif proj and random.random() < 0.4 * p["agr"]:
                    self.act = ("jump", tw, 0)
            self.last_threat = True
        else:
            self.last_threat = False
        if self.blockt > 0:
            self.blockt -= 1
            inp["move"] = -tw
            return inp
        if self.act is not None:
            kind = self.act[0]
            if kind == "walk":
                inp["move"] = self.act[1]
                n = self.act[2] - 1
                self.act = ("walk", self.act[1], n) if n > 0 else None
            elif kind == "jump":
                inp["jump"] = True
                inp["move"] = self.act[1]
                self.act = None
            elif kind == "atk":
                inp["attack"] = self.act[1]
                self.act = None
            elif kind == "spell":
                inp["special"] = True
                self.act = None
            return inp
        self.cd -= 1
        if self.cd > 0:
            return inp
        self.cd = p["iv"] + random.randint(0, 8)
        r = random.random()
        can = me.mana >= me.c["cost"]
        sp = me.c["spell"]
        if ad > 300:
            if can and sp in RANGED and r < p["spl"]:
                self.act = ("spell", 0, 0)
            elif r < 0.10:
                self.act = ("jump", tw, 0)
            else:
                self.act = ("walk", tw, random.randint(14, 34))
        elif ad > 135:
            if can and sp == "spin" and r < p["spl"]:
                self.act = ("spell", 0, 0)
            elif can and sp in RANGED and r < p["spl"] * 0.6:
                self.act = ("spell", 0, 0)
            elif r < p["agr"]:
                self.act = ("walk", tw, random.randint(8, 18))
        else:
            if can and r < p["spl"] * 0.45:
                self.act = ("spell", 0, 0)
            elif ad > 98:
                if r < 0.6:
                    self.act = ("walk", tw, 5)
                else:
                    self.act = ("atk", random.choice(("LK", "HK")), 0)
            elif random.random() > p["agr"] + 0.25:
                pass
            else:
                r2 = random.random()
                if r2 < 0.18:
                    self.act = ("walk", -tw, random.randint(10, 20))
                elif r2 < 0.26:
                    self.act = ("jump", -tw, 0)
                else:
                    self.act = ("atk", random.choice(("LP", "LP", "HP", "LK", "LK", "HK")), 0)
        return inp


# ----------------------------------------------------------------------------
# MAÇ (iki dövüşçü, mermiler, raundlar)
# ----------------------------------------------------------------------------
class Match(object):
    def __init__(self, VW, c1, c2, level=1, demo=False, weather="clear", wtint=0,
                 boss=False, mwins=0):
        self.VW = VW
        self.boss = bool(boss)
        self.mwins = mwins          # kampanyada kazanılan maç sayısı (üstte gösterilir)
        self.weather = Weather(weather, VW, wtint)
        self.p1 = Fighter(c1, VW * 0.3, 1, 0)
        self.p2 = Fighter(c2, VW * 0.7, -1, 1)
        self.ai1 = AI(level) if demo else None
        self.ai2 = AI(min(2, level + 1) if boss else level)   # Boss bir kademe sert oynar
        self.wins = [0, 0]
        self.round = 0
        self.parts = []
        self.texts = []
        self.projs = []
        self.shake = 0.0
        self.hype = 0              # seyirci coşkusu (kare)
        self.hitstop = 0
        self.slow = 0
        self.frame = 0
        self.done = False
        self.winner = None
        self.rwin = None
        self.banner_text = ""
        self.banner_t = 0
        self.banner_max = 1
        self.banner_col = (255, 255, 255)
        self.combo_n = 0
        self.combo_t = 0
        self.combo_who = 0
        self.cast_flash = 0
        self.cast_color = (255, 255, 255)
        self.bolt_flash = 0
        self.phase = "intro"
        self.pt = 0
        self.timer = ROUND_TIME * FPS
        self.start_round()

    # --- yardımcılar -------------------------------------------------------
    def banner(self, s, col, frames):
        self.banner_text = s
        self.banner_col = col
        self.banner_t = frames
        self.banner_max = frames

    def float_text(self, s, x, y, col):
        self.texts.append([s, x, y, 50, col])

    def burst(self, x, y, col, n=10, spd=5.0, grav=0.25, size=4, life=22):
        for _ in range(n):
            a = random.uniform(0, 6.283)
            s = random.uniform(0.3, 1.0) * spd
            self.parts.append([x, y, math.cos(a) * s, math.sin(a) * s - 1.0,
                               life + random.randint(-6, 6), col, size, grav])
        if len(self.parts) > 260:
            del self.parts[:len(self.parts) - 260]

    def dust(self, x, y):
        self.burst(x, y - 4, (200, 190, 170), 7, 3.0, 0.05, 4, 18)

    def start_round(self):
        self.round += 1
        self.p1.reset(self.VW * 0.3, 1)
        self.p2.reset(self.VW * 0.7, -1)
        self.projs = []
        self.timer = ROUND_TIME * FPS
        self.phase = "intro"
        self.pt = 0
        self.rwin = None
        self.slow = 0
        self.combo_t = 0
        if self.boss and self.round == 1:
            self.banner(T("boss"), (255, 70, 50), 70)
        else:
            self.banner(T("round", self.round), (255, 255, 255), 70)
        sfx("round")

    def end_round(self, winner, ko=False):
        if self.phase != "fight":
            return
        self.phase = "end"
        self.pt = 0
        self.rwin = winner
        if winner is not None:
            self.wins[winner.idx] += 1
        else:
            self.wins[0] += 1
            self.wins[1] += 1
        if ko:
            self.slow = 75
            self.hype = 300
            self.banner("K.O.", (255, 70, 50), 150)
            sfx("ko")
        else:
            self.banner(T("time_up"), (255, 220, 80), 120)

    def timeout(self):
        a, b = self.p1, self.p2
        if a.hp > b.hp:
            self.end_round(a)
        elif b.hp > a.hp:
            self.end_round(b)
        else:
            self.end_round(None)

    def next_round(self):
        w0, w1 = self.wins
        if w0 >= 2 or w1 >= 2:
            self.done = True
            if w0 != w1:
                self.winner = 0 if w0 > w1 else 1
            else:
                self.winner = 0 if self.p1.hp >= self.p2.hp else 1
            self.phase = "done"
        else:
            self.start_round()

    # --- büyüler -----------------------------------------------------------
    def spawn_spell(self, f, opp):
        sp = f.c["spell"]
        if sp == "fire":
            info = dict(dmg=20, stun=26, kb=9, knock=True, kind="fire", gain=0)
            self.projs.append(Proj(f, "fire", f.x + f.facing * 46, f.y - 92,
                                   f.facing * 10.5, 22, info))
        elif sp == "ice":
            info = dict(dmg=10, stun=20, kb=3, knock=False, kind="ice", freeze=55, gain=0)
            self.projs.append(Proj(f, "ice", f.x + f.facing * 46, f.y - 80,
                                   f.facing * 8.0, 20, info))
        elif sp == "bolt":
            info = dict(dmg=26, stun=30, kb=10, knock=True, kind="bolt", unblock=True, gain=0)
            self.projs.append(Proj(f, "bolt", opp.x, 0, 0, 34, info))
        elif sp == "orb":
            c = f.c
            info = dict(dmg=c.get("odmg", 14), stun=c.get("ostun", 22), kb=c.get("okb", 6),
                        knock=c.get("oknock", False), kind="orb", gain=0)
            pr = Proj(f, "orb", f.x + f.facing * 46, f.y - 88,
                      f.facing * c.get("ospd", 10.0), c.get("orad", 20), info)
            pr.col = c["color"]
            self.projs.append(pr)

    # --- vuruş çözümleme ---------------------------------------------------
    def hit(self, att, d, info, pos):
        if self.phase != "fight":
            return False
        if d.inv > 0 or d.state in ("ko", "down", "getup"):
            return False
        dirn = 1 if d.x >= att.x else -1
        blk = (d.blocking and d.on_ground() and not info.get("unblock")
               and d.state in ("idle", "walk", "crouch", "block"))
        if blk:
            dmg = max(1, int(info["dmg"] * 0.15))
            d.hp = max(1, d.hp - dmg)
            d.vx = dirn * (info["kb"] * 0.5 + 1.5)
            d.set_state("block")
            d.stun = 10
            d.blocking = True
            self.burst(pos[0], pos[1], (140, 200, 255), 6, 4.0, 0.1, 3, 14)
            sfx("block")
            self.hitstop = 3
            att.mana = min(100.0, att.mana + 2)
            return True
        scale = max(0.45, 1.0 - 0.1 * d.combo)
        dmg = max(1, int(round(info["dmg"] * scale)))
        d.hp -= dmg
        d.combo += 1
        att.mana = min(100.0, att.mana + info.get("gain", 5))
        d.mana = min(100.0, d.mana + 4)
        d.flash = 6
        d.atk = None
        if d.combo >= 2:
            self.combo_n = d.combo
            self.combo_who = att.idx
            self.combo_t = 80
        heavy = bool(info.get("knock")) or dmg >= 11
        if heavy or d.combo >= 3:
            self.hype = max(self.hype, 70)
        self.hitstop = 7 if heavy else 4
        self.shake = max(self.shake, 4 + dmg * 0.4)
        self.burst(pos[0], pos[1], (255, 245, 170), 8 + dmg // 2, 6.0, 0.2, 4, 18)
        kind = info.get("kind")
        if kind == "punch":
            sfx("punch_h" if heavy else "punch_l")
        elif kind == "kick":
            sfx("kick_h" if heavy else "kick_l")
        elif kind == "spin":
            sfx("spinhit")
        else:
            sfx("magichit")
        if heavy and d.hp > 0:
            sfx("grunt")
        if d.hp <= 0:
            d.hp = 0
            d.set_state("ko")
            d.vy = -9.0
            d.y -= 2
            d.vx = dirn * 7.0
            self.end_round(att, ko=True)
        elif d.state == "frozen" and not info.get("knock"):
            pass
        elif info.get("freeze") and d.on_ground():
            d.frozen = info["freeze"]
            d.set_state("frozen")
            d.vx = 0.0
        elif info.get("knock") or not d.on_ground():
            d.frozen = 0
            d.set_state("down")
            d.vy = -8.0
            d.y -= 2
            d.vx = dirn * info["kb"] * 0.7
        else:
            d.frozen = 0
            d.set_state("hit")
            d.stun = info["stun"]
            d.vx = dirn * info["kb"]
        if d.x <= PAD + 1 or d.x >= self.VW - PAD - 1:
            att.x -= dirn * info["kb"] * 0.8
        return True

    def melee(self):
        pairs = [(self.p1, self.p2), (self.p2, self.p1)]
        if self.frame % 2:
            pairs.reverse()
        for a, d in pairs:
            if a.state == "attack" and not a.hit_done and a.atk:
                at = ATK[a.atk]
                if at["su"] <= a.atk_t < at["su"] + at["ac"]:
                    bx = a.melee_box()
                    if boxes_overlap(bx, d.hurt()):
                        info = dict(dmg=at["dmg"], stun=at["stun"], kb=at["kb"],
                                    knock=at["knock"], kind=at["kind"],
                                    gain=8 if at["heavy"] else 5)
                        pos = (d.x - a.facing * 8, (bx[1] + bx[3]) / 2.0)
                        if self.hit(a, d, info, pos):
                            a.hit_done = True
            elif a.state == "spin":
                if a.t % 7 == 1:
                    a.hit_done = False
                if not a.hit_done and boxes_overlap(a.spin_box(), d.hurt()):
                    last = a.t >= SPIN_LEN - 8
                    info = dict(dmg=10 if last else 6, stun=16, kb=6 if last else 2,
                                knock=last, kind="spin", gain=0)
                    if self.hit(a, d, info, (d.x, d.y - 90)):
                        a.hit_done = True

    def update_projs(self):
        for pr in self.projs:
            pr.t += 1
            tgt = self.p2 if pr.owner is self.p1 else self.p1
            if pr.kind == "bolt":
                if pr.t < 24:
                    pr.x += clamp(tgt.x - pr.x, -8, 8)
                elif pr.t == 36:
                    pts = [(pr.x, 0)]
                    y = 0
                    while y < GROUND:
                        y += random.randint(28, 52)
                        pts.append((pr.x + random.randint(-22, 22), min(y, GROUND)))
                    pts[-1] = (pr.x, GROUND)
                    pr.zig = pts
                    self.shake = max(self.shake, 9)
                    self.bolt_flash = 6
                    sfx("bolt")
                    self.burst(pr.x, GROUND - 4, (255, 240, 120), 18, 6.0, 0.3, 4, 26)
                    if boxes_overlap(pr.box(), tgt.hurt()):
                        self.hit(pr.owner, tgt, pr.info, (pr.x, GROUND - 80))
                elif pr.t > 50:
                    pr.dead = True
            else:
                pr.x += pr.vx
                if pr.x < -40 or pr.x > self.VW + 40:
                    pr.dead = True
                    continue
                if pr.kind == "fire" and pr.t % 2 == 0:
                    self.parts.append([pr.x - pr.vx, pr.y + random.randint(-8, 8), 0, -0.5, 12,
                                       random.choice(((255, 150, 30), (255, 90, 20), (255, 220, 80))),
                                       5, -0.02])
                elif pr.kind == "ice" and pr.t % 3 == 0:
                    self.parts.append([pr.x - pr.vx, pr.y + random.randint(-10, 10), 0, 0.4, 16,
                                       (220, 245, 255), 3, 0.02])
                elif pr.kind == "orb" and pr.t % 3 == 0:
                    self.parts.append([pr.x - pr.vx, pr.y + random.randint(-8, 8), 0, 0.2, 14,
                                       pr.col or (255, 255, 255), 4, 0.0])
                if boxes_overlap(pr.box(), tgt.hurt()):
                    if self.hit(pr.owner, tgt, pr.info, (pr.x, pr.y)):
                        pr.dead = True
                        col = (pr.col or (255, 255, 255)) if pr.kind == "orb" else (
                            (255, 150, 40) if pr.kind == "fire" else (170, 230, 255))
                        self.burst(pr.x, pr.y, col, 16, 6.0, 0.2, 5, 24)
        live = [p for p in self.projs if p.kind != "bolt"]
        for i in range(len(live)):
            for j in range(i + 1, len(live)):
                a, b = live[i], live[j]
                if a.owner is not b.owner and abs(a.x - b.x) < 38 and abs(a.y - b.y) < 50:
                    a.dead = b.dead = True
                    self.burst((a.x + b.x) / 2, a.y, (255, 255, 255), 20, 7.0, 0.15, 5, 24)
                    sfx("block")
        self.projs = [p for p in self.projs if not p.dead]

    # --- ana adım ----------------------------------------------------------
    def fx(self):
        self.weather.update()
        if self.boss and self.frame % 5 == 0 and self.p2.state != "ko":
            b = self.p2     # Boss'un etrafında yükselen kor parçacıkları
            self.parts.append([b.x + random.uniform(-26, 26), b.y - random.uniform(10, 170),
                               random.uniform(-0.3, 0.3), -1.0, 26,
                               random.choice(((255, 90, 40), (255, 170, 60), (255, 60, 80))),
                               4, -0.02])
        wd = self.weather.wind * 0.25
        for q in self.parts:
            q[0] += q[2] + wd
            q[1] += q[3]
            q[3] += q[7]
            q[4] -= 1
        self.parts = [q for q in self.parts if q[4] > 0]
        for t in self.texts:
            t[2] -= 0.8
            t[3] -= 1
        self.texts = [t for t in self.texts if t[3] > 0]
        self.shake *= 0.82
        if self.hype > 0:
            self.hype -= 1
        if self.banner_t > 0:
            self.banner_t -= 1
        if self.combo_t > 0:
            self.combo_t -= 1
        if self.cast_flash > 0:
            self.cast_flash -= 1
        if self.bolt_flash > 0:
            self.bolt_flash -= 1
        for f in (self.p1, self.p2):
            if f.trail > f.hp:
                f.trail = max(float(f.hp), f.trail - 0.7)

    def step(self, inp1):
        self.frame += 1
        if self.hitstop > 0:
            self.hitstop -= 1
            self.fx()
            return
        if self.slow > 0:
            self.slow -= 1
            if self.frame % 3:
                self.fx()
                return
        ph = self.phase
        self.pt += 1
        i1 = i2 = NOINP
        if ph == "intro":
            if self.pt == 70:
                self.banner(T("fight"), (255, 220, 60), 50)
            if self.pt >= 120:
                self.phase = "fight"
                self.pt = 0
        elif ph == "fight":
            i1 = self.ai1.think(self.p1, self.p2, self) if self.ai1 else inp1
            i2 = self.ai2.think(self.p2, self.p1, self)
            self.timer -= 1
            if self.timer <= 0:
                self.timeout()
        elif ph == "end":
            w = self.rwin
            if self.pt >= 50 and w is not None and w.state in ("idle", "walk", "crouch"):
                w.set_state("win")
            if self.pt >= 200:
                self.next_round()
        self.p1.update(i1, self.p2, self)
        self.p2.update(i2, self.p1, self)
        if self.phase == "fight":
            self.melee()
        self.update_projs()
        a, b = self.p1, self.p2
        dx = b.x - a.x
        if abs(dx) < 44 and a.on_ground() and b.on_ground():
            push = (44 - abs(dx)) / 2.0
            s = 1 if dx >= 0 else -1
            a.x -= s * push
            b.x += s * push
            a.x = clamp(a.x, PAD, self.VW - PAD)
            b.x = clamp(b.x, PAD, self.VW - PAD)
        self.fx()

# ----------------------------------------------------------------------------
# ÇİZİM: iskelet pozları + 2 kemikli (IK) uzuvlar
# ----------------------------------------------------------------------------
def ik2(ax, ay, tx, ty, l1, l2, bend):
    dx = tx - ax
    dy = ty - ay
    dist = math.hypot(dx, dy)
    if dist < 0.001:
        dist = 0.001
    maxd = l1 + l2 - 0.5
    if dist > maxd:
        k = maxd / dist
        dx *= k
        dy *= k
        tx = ax + dx
        ty = ay + dy
        dist = maxd
    a = (l1 * l1 - l2 * l2 + dist * dist) / (2 * dist)
    h = math.sqrt(max(0.0, l1 * l1 - a * a))
    mx = ax + dx * a / dist
    my = ay + dy * a / dist
    return (mx + (-dy / dist) * h * bend, my + (dx / dist) * h * bend), (tx, ty)


def rot_pt(p, c, ang):
    ca = math.cos(ang)
    sa = math.sin(ang)
    x = p[0] - c[0]
    y = p[1] - c[1]
    return (c[0] + x * ca - y * sa, c[1] + x * sa + y * ca)


def P_stand(t):
    b = math.sin(t * 0.1)
    hy = -58 + b * 1.2
    sx = 5
    sy = hy - 52
    return dict(hip=(0, hy), sh=(sx, sy), head=(sx + 4, sy - 23),
                hf=(sx + 30, sy + 6 + b), hb=(sx + 18, sy + 22 - b),
                ff=(24, 0), fb=(-22, 0))


def P_crouch():
    return dict(hip=(-2, -30), sh=(6, -74), head=(11, -96), hf=(36, -70),
                hb=(24, -56), ff=(30, 0), fb=(-26, 0))


def P_jump(f):
    down = f.vy > 2
    return dict(hip=(0, -60), sh=(4, -110), head=(8, -133), hf=(34, -104),
                hb=(20, -90), ff=(22, -14 if down else -30), fb=(-12, -6 if down else -16))


def apply_attack(P, f):
    a = ATK[f.atk]
    tt = f.atk_t
    su, ac, rc = a["su"], a["ac"], a["rc"]
    if tt < su:
        e = (tt + 1) / float(su)
    elif tt < su + ac:
        e = 1.0
    else:
        e = max(0.0, 1.0 - (tt - su - ac + 1) / float(rc))
    e = e * e * (3 - 2 * e)
    sx, sy = P["sh"]
    hx, hy = P["hip"]
    hdx, hdy = P["head"]
    if a["kind"] == "punch":
        lunge = max(0, a["reach"] - 56) * e
        P["hip"] = (hx + lunge * 0.6, hy)
        P["sh"] = (sx + lunge, sy)
        P["head"] = (hdx + lunge * 1.1, hdy)
        P["ff"] = (P["ff"][0] + lunge * 0.8, P["ff"][1])
        start = -8 if a["heavy"] else 14
        P["hf"] = (P["sh"][0] + start + e * (50 - start), P["sh"][1] + 8 - e * 10)
        P["hb"] = (P["sh"][0] + 14, P["sh"][1] + 24)
    else:
        lunge = (22 if a["heavy"] else 14) * e
        P["hip"] = (hx + lunge, hy)
        P["sh"] = (sx + lunge * 0.4 - e * 12, sy)
        P["head"] = (hdx + lunge * 0.4 - e * 16, hdy)
        if f.atk_crouch:
            ky = -14
        else:
            ky = -92 if a["heavy"] else -44
        P["ff"] = (lerp(P["ff"][0], a["reach"] - 8, e), lerp(P["ff"][1], ky, e))
        P["fb"] = (hx + lunge - 18, P["fb"][1])
        P["hf"] = (P["sh"][0] + 24, P["sh"][1] + 14)
        P["hb"] = (P["sh"][0] - 6, P["sh"][1] + 22)
    return P


def get_pose(f):
    st = f.state
    t = f.anim
    c = f.c
    if st == "walk":
        P = P_stand(t)
        ph = t * 0.28
        P["ff"] = (14 + 20 * math.sin(ph), -9 * max(0.0, math.cos(ph)))
        P["fb"] = (-14 - 20 * math.sin(ph), -9 * max(0.0, -math.cos(ph)))
        return P
    if st in ("crouch", "getup"):
        return P_crouch()
    if st == "jump":
        return P_jump(f)
    if st == "attack":
        if f.atk_crouch:
            base = P_crouch()
        elif not f.on_ground():
            base = P_jump(f)
        else:
            base = P_stand(t)
        return apply_attack(base, f)
    if st == "cast":
        P = P_stand(t)
        p = min(1.0, f.t / float(max(1, c["startup"])))
        sx, sy = P["sh"]
        if p < 0.6:
            q = p / 0.6
            P["hf"] = (lerp(sx + 30, sx + 6, q), sy + lerp(6, 20, q))
            P["hb"] = (lerp(sx + 18, sx + 2, q), sy + lerp(22, 26, q))
            P["sh"] = (sx - q * 4, sy)
        else:
            q = (p - 0.6) / 0.4
            P["hf"] = (sx + lerp(6, 54, q), sy + lerp(20, 2, q))
            P["hb"] = (sx + lerp(2, 46, q), sy + lerp(26, 10, q))
            P["sh"] = (sx + q * 6, sy)
        P["ff"] = (30, 0)
        P["fb"] = (-26, 0)
        return P
    if st == "spin":
        P = dict(hip=(0, -62), sh=(0, -110), head=(0, -133), hf=(52, -104),
                 hb=(-52, -104), ff=(56, -62), fb=(-54, -70))
        ang = f.t * 0.62
        cc = (0, -86)
        for k in P:
            P[k] = rot_pt(P[k], cc, ang)
        return P
    if st == "hit":
        P = P_stand(0)
        P["hip"] = (-5, P["hip"][1])
        P["sh"] = (-8, P["sh"][1] + 2)
        P["head"] = (-14, P["head"][1] + 4)
        P["hf"] = (P["sh"][0] + 10, P["sh"][1] + 34)
        P["hb"] = (P["sh"][0] - 8, P["sh"][1] + 34)
        P["ff"] = (12, 0)
        P["fb"] = (-30, 0)
        return P
    if st == "block":
        P = P_stand(0)
        P["hip"] = (0, -54)
        hx, hy = P["head"]
        P["hf"] = (hx + 16, hy + 4)
        P["hb"] = (hx + 8, hy + 22)
        return P
    if st in ("down", "ko"):
        if f.lying:
            return dict(hip=(-14, -14), sh=(-62, -14), head=(-84, -20), hf=(-40, -34),
                        hb=(-86, -4), ff=(30, -8), fb=(46, -3))
        P = P_stand(0)
        ang = -min(1.5, 0.3 + f.t * 0.08)
        cc = (0, -80)
        for k in P:
            P[k] = rot_pt(P[k], cc, ang)
        return P
    if st == "win":
        P = P_stand(t)
        sx, sy = P["sh"]
        P["hf"] = (sx + 10, sy - 62 + math.sin(t * 0.2) * 3)
        return P
    return P_stand(0 if st == "frozen" else t)


# ----------------------------------------------------------------------------
# 3B DÖVÜŞÇÜ: 2B iskelet pozu -> 3B eklemler -> gölgelendirilmiş mesh (uzuv/gövde/kafa)
#   Oyun mantığı (vuruş kutuları, fizik) 2B kalır; yalnızca görüntü 3B'dir.
# ----------------------------------------------------------------------------
_DEFCAM = [None]


def default_cam(surf):
    w = surf.get_width()
    c = _DEFCAM[0]
    if c is None or c.VW != w:
        c = Cam(w)
        _DEFCAM[0] = c
    return c


def line3(surf, cam, a3, b3, w, color, ol=0):
    qa = cam.proj(a3[0], a3[1], a3[2])
    qb = cam.proj(b3[0], b3[1], b3[2])
    ww = max(1, int(w * (qa[2] + qb[2]) * 0.5))
    A = (int(qa[0]), int(qa[1]))
    B = (int(qb[0]), int(qb[1]))
    if ol:
        pygame.draw.line(surf, OUTLINE, A, B, ww + ol * 2)
    pygame.draw.line(surf, color, A, B, ww)


def ell(surf, color, cx, cy, rx, ry):
    rx = max(1, int(rx))
    ry = max(1, int(ry))
    pygame.draw.ellipse(surf, color, (int(cx) - rx, int(cy) - ry, rx * 2, ry * 2))


def draw_fighter(surf, f, cam=None, shadow=True):
    c = f.c
    if cam is None:
        cam = default_cam(surf)
    fx = f.facing
    sc = c["scale"]
    P = get_pose(f)
    X0, Y0 = f.x, f.y
    flash = f.flash > 0
    frozen = f.state == "frozen"
    hurtish = f.state in ("hit", "attack", "cast", "spin", "ko", "down")
    four = c.get("arms", 2) == 4
    tor = c.get("torso", 1.0)
    q_hi = QUAL[0] >= 2
    Cn = math.cos(YAW_EPS)
    Sn = math.sin(YAW_EPS)
    F3 = (fx * Cn, 0.0, -Sn)            # dövüşçünün "ileri" yönü (kameraya doğru hafif dönük)
    SD = (fx * Sn, 0.0, Cn)             # yan eksen (+ = kameradan uzak taraf)
    UPV = (0.0, -1.0, 0.0)

    def col(cc):
        if flash:
            return mix(cc, (255, 255, 255), 0.65)
        if frozen:
            return mix(cc, (150, 220, 255), 0.55)
        return cc

    def dark(cc):
        return mix(col(cc), (0, 0, 0), 0.22)

    def S(p):
        return (p[0] * sc, p[1] * sc)

    def W3(p, lat=0.0):
        return (X0 + fx * (p[0] * Cn + lat * Sn), Y0 + p[1], -p[0] * Sn + lat * Cn)

    def J(p3):
        return (p3, cam.proj(p3[0], p3[1], p3[2]))

    # --- iskelet (2B yerel) -----------------------------------------------------------
    hip = S(P["hip"])
    sh = S(P["sh"])
    hd = S(P["head"])
    sa = (sh[0], sh[1] + 4)
    L = 27 * sc
    K = 36 * sc
    tf = S(P["ff"])
    tb = S(P["fb"])
    lift = 6.0 * sc                     # bilek, ayak izinin biraz üstünde
    ff_t = (tf[0], tf[1] - lift)
    fb_t = (tb[0], tb[1] - lift)
    hf2 = S(P["hf"])
    hb2 = S(P["hb"])
    arm_f = [sa] + list(ik2(sa[0], sa[1], hf2[0], hf2[1], L, L, 1))
    arm_b = [sa] + list(ik2(sa[0], sa[1], hb2[0], hb2[1], L, L, 1))
    hf_ = (hip[0] + 3, hip[1])
    hb_ = (hip[0] - 3, hip[1])
    leg_f = [hf_] + list(ik2(hf_[0], hf_[1], ff_t[0], ff_t[1], K, K, -1))
    leg_b = [hb_] + list(ik2(hb_[0], hb_[1], fb_t[0], fb_t[1], K, K, -1))
    SHW = 17.5 * sc * tor
    LHIP = 8.2 * sc

    parts = []                          # (derinlik, çizim fonksiyonu)

    def add(center3, fn, bias=0.0):
        parts.append((cam.dz(center3[0], center3[2]) + bias, fn))

    # --- bacaklar ---------------------------------------------------------------------
    def make_leg(leg2, lat, base_pants, base_shoe):
        p3 = [W3(leg2[0], lat), W3(leg2[1], lat), W3(leg2[2], lat)]
        dx = leg2[2][0] - leg2[1][0]
        dy = leg2[2][1] - leg2[1][1]
        dl = math.hypot(dx, dy) or 1.0
        dx /= dl
        dy /= dl
        if abs(dy) > 0.62 or dx < 0.05:
            dx, dy = 1.0, 0.0
            ay = 1.0 * sc
        else:
            ay = 0.0
        an = leg2[2]
        s0 = W3((an[0] - dx * 7 * sc, an[1] - dy * 7 * sc + ay), lat)
        s1 = W3((an[0] + dx * 15 * sc, an[1] + dy * 15 * sc + ay), lat)

        def run():
            limb(surf, cam, J(p3[0]), J(p3[1]), 9.8 * sc, 7.6 * sc, base_pants, SD, None, 6)
            limb(surf, cam, J(p3[1]), J(p3[2]), 7.6 * sc, 6.1 * sc, base_pants, SD, None, 6)
            limb(surf, cam, J(s0), J(s1), 6.8 * sc, 5.4 * sc, base_shoe, SD, None, 6)
        return p3[1], run

    # --- kollar -----------------------------------------------------------------------
    def make_arm(arm2, lat, root2, base_skin, base_glove, thick=1.0):
        a3 = W3(arm2[0], lat)
        e3 = W3(arm2[1], lat)
        h3 = W3(arm2[2], lat * 0.6)

        def run():
            limb(surf, cam, J(a3), J(e3), 6.5 * sc * thick, 5.6 * sc * thick, base_skin, SD, None, 5)
            limb(surf, cam, J(e3), J(h3), 5.6 * sc * thick, 5.0 * sc * thick, base_skin, SD,
                 (9.6 * sc, base_glove), 5)
        return e3, run

    pants_f, pants_b = col(c["pants"]), dark(c["pants"])
    shoe_f, shoe_b = col(c["shoe"]), dark(c["shoe"])
    ctr, fn = make_leg(leg_b, LHIP, pants_b, shoe_b)
    add(ctr, fn)
    ctr, fn = make_arm(arm_b, SHW, sa, dark(c["skin"]), dark(c["glove"]))
    add(ctr, fn)
    if four:
        mid = (lerp(sh[0], hip[0], 0.4), lerp(sh[1], hip[1], 0.4))
        t2f = S((P["hf"][0] - 2, P["hf"][1] + 26))
        t2b = S((P["hb"][0] - 38, P["hb"][1] + 16))
        arm_f2 = [mid] + list(ik2(mid[0], mid[1], t2f[0], t2f[1], L, L, 1))
        arm_b2 = [mid] + list(ik2(mid[0], mid[1], t2b[0], t2b[1], L, L, 1))
        ctr, fn = make_arm(arm_b2, SHW * 0.95, mid, dark(c["skin"]), dark(c["glove"]), 1.1)
        add(ctr, fn)

    # --- gövde ------------------------------------------------------------------------
    hip3 = W3(hip)
    sh3 = W3((sh[0], sh[1] + 2 * sc))

    def torso_run():
        loft(surf, cam, J(hip3), J(sh3), F3, SD, 11.6 * sc * tor, 14.6 * sc * tor,
             12.0 * sc * tor, 20.0 * sc * tor, col(c["top"]), True, 8)
        b3 = W3((hip[0] + 0.5, hip[1] - 8 * sc))
        loft(surf, cam, J(hip3), J(b3), F3, SD, 12.4 * sc * tor, 15.6 * sc * tor,
             12.4 * sc * tor, 15.6 * sc * tor, col(c["belt"]), False, 6)
    add(((hip3[0] + sh3[0]) * 0.5, 0, (hip3[2] + sh3[2]) * 0.5), torso_run)

    def neck_run():                     # boyun: her zaman kafadan hemen önce çizilir
        n0 = W3((sh[0], sh[1] - 2 * sc))
        n1 = W3((hd[0] - 1 * sc, hd[1] + 6 * sc))
        limb(surf, cam, J(n0), J(n1), 7.0 * sc, 6.4 * sc, col(c["skin"]), SD, None, 5)

    ctr, fn = make_leg(leg_f, -LHIP, pants_f, shoe_f)
    add(ctr, fn)
    if four:
        ctr, fn = make_arm(arm_f2, -SHW * 0.95, mid, col(c["skin"]), col(c["glove"]), 1.1)
        add(ctr, fn)

    # --- kafa -------------------------------------------------------------------------
    H = W3(hd)

    def head_run():
        r = 17.0 * sc
        style = c["style"]
        hairc = col(c["hair"])
        skinc = col(c["skin"])

        def dv(a, b, cc):
            return (F3[0] * a + SD[0] * b + UPV[0] * cc, F3[1] * a + SD[1] * b + UPV[1] * cc,
                    F3[2] * a + SD[2] * b + UPV[2] * cc)

        def at(a, b, cc, k):
            v = dv(a, b, cc)
            return (H[0] + v[0] * k, H[1] + v[1] * k, H[2] + v[2] * k)

        def sph(p3, rad, base, ol=2):
            q = cam.proj(p3[0], p3[1], p3[2])
            draw_ball(surf, cam, q[0], q[1], rad * q[2], base, ol)

        def cone(p0, p1, r0, r1, base, n=5):
            limb(surf, cam, J(p0), J(p1), r0, r1, base, SD, None, n)

        # (1) kafanın ARKASINDA kalanlar
        if style == "demon":
            horn = col((236, 226, 190))
            for sg in (1, -1):
                b0 = at(-0.10, 0.46 * sg, 0.70, r)
                b1 = at(-0.60, 0.85 * sg, 1.0 + 26 * sc / r, r)
                cone(b0, b1, 6.5 * sc, 0.9 * sc, horn, 5)
        if style == "pony":
            sw = math.sin(f.anim * 0.18) * 5
            lat = math.sin(f.anim * 0.13) * 3.0
            t0 = at(-0.70, 0.0, 0.35, r)
            t1 = (H[0] + F3[0] * -(26 + sw) * sc + SD[0] * lat, H[1] - 2 * sc,
                  H[2] + F3[2] * -(26 + sw) * sc + SD[2] * lat)
            t2 = (H[0] + F3[0] * -(30 + sw * 1.4) * sc + SD[0] * lat * 1.6, H[1] + 22 * sc,
                  H[2] + F3[2] * -(30 + sw * 1.4) * sc + SD[2] * lat * 1.6)
            cone(t0, t1, 4.6 * sc, 3.6 * sc, hairc, 5)
            cone(t1, t2, 3.6 * sc, 1.6 * sc, hairc, 5)
        spikes_front = []
        if style == "spiky":
            dirs = [(-170, 0.0), (-140, 0.0), (-110, 0.0), (-80, 0.0), (-50, 0.0)]
            if q_hi:
                dirs += [(-125, 0.75), (-125, -0.75), (-80, 0.8), (-80, -0.8)]
            for ang, lat in dirs:
                a = math.radians(ang)
                a_, c_, b_ = math.cos(a), -math.sin(a), lat
                ln_ = math.sqrt(a_ * a_ + b_ * b_ + c_ * c_)
                a_ /= ln_
                b_ /= ln_
                c_ /= ln_
                p0 = at(a_, b_, c_, r * 0.74)
                p1 = at(a_, b_, c_, r + 13 * sc)
                z = cam.rot(*dv(a_, b_, c_))[2]
                if z > 0.15:
                    cone(p0, p1, 6.2 * sc, 0.8 * sc, hairc, 5)
                else:
                    spikes_front.append((p0, p1))
        band_pts = None
        band_back = []
        band_front = []
        if c["band"]:
            bw_ = col(c["band"])
            hh = (H[0], H[1] - 7 * sc, H[2])
            br = r * 0.97 + 1.0
            nseg = 14 if q_hi else 10
            ring = []
            for k in range(nseg + 1):
                th = k * 2.0 * math.pi / nseg
                cs_, sn_ = math.cos(th), math.sin(th)
                ring.append((hh[0] + (F3[0] * cs_ + SD[0] * sn_) * br, hh[1],
                             hh[2] + (F3[2] * cs_ + SD[2] * sn_) * br, math.sin(th)))
            for k in range(nseg):
                midd = (ring[k][3] + ring[k + 1][3]) * 0.5
                # math.sin(th) > 0 : SD yönü = kameradan uzak taraf
                (band_back if midd > 0 else band_front).append((ring[k], ring[k + 1]))
            wv = math.sin(f.anim * 0.25) * 4
            for off, lat in ((0, 2.5), (7, -2.5)):
                st = (hh[0] - F3[0] * br + SD[0] * lat, hh[1], hh[2] - F3[2] * br + SD[2] * lat)
                en = (H[0] - F3[0] * (34 + off) * sc + SD[0] * lat * 1.5,
                      H[1] + (-6 + wv + off * 0.5) * sc,
                      H[2] - F3[2] * (34 + off) * sc + SD[2] * lat * 1.5)
                line3(surf, cam, st, en, 3.0 * sc + 1, bw_, 2)
            for a_, b_ in band_back:
                line3(surf, cam, a_, b_, 5, bw_, 2)

        # (2) kafa küreleri
        if style in ("short", "spiky", "pony"):
            sph((H[0] - F3[0] * 3 * sc, H[1] - 3 * sc, H[2] - F3[2] * 3 * sc), r + 1, hairc, 2)
            fr = r * 0.88
            Hf = (H[0] + F3[0] * 3 * sc, H[1] + 2 * sc, H[2] + F3[2] * 3 * sc)
            sph(Hf, fr, skinc, 0)
        else:
            fr = r
            Hf = H
            sph(H, r, skinc, 2)
            if style == "bald":
                sph(at(0.55, 0.0, -0.56, r), 7.5 * sc, hairc, 2)
                sph(at(0.66, 0.0, -0.18, r), 5.5 * sc, skinc, 0)

        # (3) önde kalanlar
        for p0, p1 in spikes_front:
            cone(p0, p1, 6.2 * sc, 0.8 * sc, hairc, 5)
        if c["band"]:
            for a_, b_ in band_front:
                line3(surf, cam, a_, b_, 5, bw_, 2)

        # (4) yüz
        def face_pt(a, b, cc, k=0.97):
            n = math.sqrt(a * a + b * b + cc * cc)
            v = dv(a / n, b / n, cc / n)
            return (Hf[0] + v[0] * fr * k, Hf[1] + v[1] * fr * k, Hf[2] + v[2] * fr * k), v

        demon = style == "demon"
        for sg in (1, -1):
            pos, v = face_pt(0.88, 0.40 * sg, 0.04)
            ez = cam.rot(v[0], v[1], v[2])[2]
            if ez > -0.12:
                continue
            q = cam.proj(pos[0], pos[1], pos[2])
            wf = clamp(-ez, 0.3, 1.0)
            R = (5.0 if demon else 4.6) * sc * q[2]
            if demon:
                ell(surf, col((255, 235, 70)), q[0], q[1], R * wf, R)
                pygame.draw.line(surf, (60, 10, 10), (int(q[0]), int(q[1] - R)),
                                 (int(q[0]), int(q[1] + R - 2)), 2)
            else:
                ell(surf, (255, 255, 255), q[0], q[1], R * wf, R)
                fcx = cam.rot(F3[0], F3[1], F3[2])[0] * 1.8 * q[2]
                ell(surf, (20, 20, 30), q[0] + fcx * wf, q[1], R * 0.52 * wf, R * 0.52)
            if True:
                i0, _ = face_pt(0.90, 0.14 * sg, 0.36)
                o0, _ = face_pt(0.80, 0.62 * sg, 0.27 - (0.1 if f.state == "hit" else 0.0))
                line3(surf, cam, i0, o0, 2.2, (30, 20, 20))
        if hurtish and not demon:
            pos, v = face_pt(0.98, 0.0, -0.34)
            if cam.rot(v[0], v[1], v[2])[2] < -0.1:
                q = cam.proj(pos[0], pos[1], pos[2])
                ell(surf, (110, 30, 30), q[0], q[1], 3.2 * sc * q[2], 3.2 * sc * q[2])
        if demon:
            pos, v = face_pt(0.96, 0.0, 0.52, 0.99)
            if cam.rot(v[0], v[1], v[2])[2] < -0.05:
                sph(pos, 3.6 * sc, col((255, 60, 60)), 1)
            if not hurtish and cam.rot(F3[0], F3[1], F3[2])[2] < -0.25:
                a1, _ = face_pt(0.95, -0.34, -0.36)
                a2, _ = face_pt(0.95, 0.34, -0.36)
                line3(surf, cam, a1, a2, 3.0, (50, 10, 30))
            for sg in (1, -1):
                fa, v = face_pt(0.96, 0.16 * sg, -0.40)
                if cam.rot(v[0], v[1], v[2])[2] < -0.05:
                    fb = (fa[0], fa[1] + 7 * sc, fa[2])
                    cone(fa, fb, 2.2 * sc, 0.3 * sc, (245, 240, 225), 4)

    add(H, neck_run, -4.9)
    add(H, head_run, -5.0)
    ctr, fn = make_arm(arm_f, -SHW, sa, col(c["skin"]), col(c["glove"]))
    add(ctr, fn, -1.0)

    # --- çizim -------------------------------------------------------------------------
    if shadow:
        gy = getattr(f, "gy", GROUND)
        draw_shadow(surf, cam, X0, gy, sc, clamp((gy - Y0) / 150.0, 0.0, 1.0))
    parts.sort(key=lambda t: -t[0])
    for _, fn_ in parts:
        fn_()

    # --- efektler ----------------------------------------------------------------------
    cc = c["color"]
    if f.state == "cast":
        p = min(1.0, f.t / float(max(1, c["startup"])))
        if p < 1.0:
            q = cam.proj(*W3(S((P["sh"][0] + 36, P["sh"][1] + 8))))
            rad = int(lerp(46, 8, p) * q[2])
            pygame.draw.circle(surf, cc, (int(q[0]), int(q[1])), max(2, rad), 3)
            pygame.draw.circle(surf, mix(cc, (255, 255, 255), 0.6), (int(q[0]), int(q[1])),
                               max(1, int((4 + p * 12) * q[2])))
        else:
            q = cam.proj(*W3(S((P["hf"][0] + 6, P["hf"][1]))))
            pygame.draw.circle(surf, mix(cc, (255, 255, 255), 0.5), (int(q[0]), int(q[1])),
                               max(2, int(10 * q[2])))
    elif f.state == "spin":
        cx3 = (X0, Y0 - 86 * sc, 0.0)
        for k in range(3):
            rr = (60 + k * 8) * sc
            ang = f.t * 0.5 + k * 2.1
            pts = []
            for i in range(9):
                a = ang + 1.7 * i / 8.0
                pts.append(cam.proj(cx3[0] + math.cos(a) * rr, cx3[1] + math.sin(a) * rr,
                                    math.sin(a * 1.3) * 18))
            wd = max(2, int(5 * pts[4][2]))
            pygame.draw.lines(surf, mix(cc, (255, 255, 255), 0.3 * k), False,
                              [(int(q_[0]), int(q_[1])) for q_ in pts], wd)
    elif frozen:
        _ice_block(surf, cam, X0, Y0)
    if (not hasattr(f, "gy")) and f.state in ("idle", "walk", "crouch") \
            and f.mana >= c["cost"] and f.anim % 40 < 20:
        q = cam.proj(X0 - fx * 4, Y0 - 168 * sc - (30 if four else 0), 0.0)
        pygame.draw.circle(surf, cc, (int(q[0]), int(q[1])), max(2, int(4 * q[2])))


def _ice_block(surf, cam, x, y):
    cs = []
    for i in range(8):
        cs.append(cam.proj(x + (-38 if not i & 1 else 38), y + (-158 if not i & 2 else 4),
                           -26 if not i & 4 else 26))
    xs = [int(p[0]) for p in cs]
    ys = [int(p[1]) for p in cs]
    x0, y0 = min(xs) - 4, min(ys) - 4
    w, h = max(xs) - x0 + 8, max(ys) - y0 + 8
    tmp = pygame.Surface((w, h), pygame.SRCALPHA)
    faces = ((4, 5, 7, 6), (0, 2, 6, 4), (1, 3, 7, 5), (0, 1, 3, 2), (0, 1, 5, 4), (2, 3, 7, 6))
    fl = sorted(faces, key=lambda fc: -sum(cs[i][3] for i in fc))
    for fc in fl:
        pts = [(int(cs[i][0]) - x0, int(cs[i][1]) - y0) for i in fc]
        pygame.draw.polygon(tmp, (190, 235, 255, 70), pts)
        pygame.draw.polygon(tmp, (225, 248, 255, 230), pts, 3)
    pygame.draw.line(tmp, (255, 255, 255, 230), (int(cs[3][0]) - x0 + 10, int(cs[3][1]) - y0 - 30),
                     (int(cs[3][0]) - x0 + 10, int(cs[3][1]) - y0 - 70), 3)
    surf.blit(tmp, (x0, y0))


# ----------------------------------------------------------------------------
# MERMİLER (3B: perspektifli konum/boyut, zeminde gölge, gölgelendirilmiş küre/kristal)
# ----------------------------------------------------------------------------
def _floor_shadow(surf, cam, x, rad):
    q = cam.proj(x, GROUND, 0.0)
    w = int(rad * 2.2 * q[2])
    if w < 6:
        return
    h = max(4, int(w * 0.28))
    img = _shd3.get((w, h, "p"))
    if img is None:
        if len(_shd3) > 60:
            _shd3.clear()
        img = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.ellipse(img, (0, 0, 0, 90), (0, 0, w, h))
        _shd3[(w, h, "p")] = img
    surf.blit(img, (int(q[0] - w // 2), int(q[1] - h // 2)))


def draw_proj(surf, p, frame, cam=None):
    if cam is None:
        cam = default_cam(surf)
    q = cam.proj(p.x, p.y, 0.0)
    x, y, s = int(q[0]), int(q[1]), q[2]
    if p.kind != "bolt":
        _floor_shadow(surf, cam, p.x, p.r)
    if p.kind == "fire":
        d = -1 if p.vx > 0 else 1
        for i in range(5, 0, -1):
            rr = int(p.r * (0.85 - i * 0.12) * s)
            tq = cam.proj(p.x + d * i * 11, p.y, 0.0)
            pygame.draw.circle(surf, mix((255, 120, 20), (150, 25, 10), i / 5.0),
                               (int(tq[0]), int(tq[1]) + random.randint(-2, 2)), max(3, rr))
        pygame.draw.circle(surf, (255, 140, 30), (x, y), int(p.r * s))
        pygame.draw.circle(surf, (255, 210, 60), (x, y), int(p.r * 0.72 * s))
        pygame.draw.circle(surf, (255, 250, 220), (x, y), max(1, int(p.r * 0.38 * s)))
    elif p.kind == "ice":
        sg = 1 if p.vx > 0 else -1
        _ice_shard(surf, cam, p.x, p.y, sg, 34, 22, 18, 14, (170, 230, 255))
        _ice_shard(surf, cam, p.x - sg * 38, p.y, sg, 14, 14, 9, 7, (120, 200, 245))
    elif p.kind == "orb":
        oc = p.col or (255, 255, 255)
        d = -1 if p.vx > 0 else 1
        for i in range(4, 0, -1):
            tq = cam.proj(p.x + d * i * 9, p.y, 0.0)
            pygame.draw.circle(surf, mix(oc, (0, 0, 0), 0.55), (int(tq[0]), int(tq[1])),
                               max(3, int(p.r * (0.8 - i * 0.13) * s)))
        R = p.r * s
        pygame.draw.circle(surf, mix(oc, (255, 255, 255), 0.35), (x, y), int(R + 5 * s), 1)
        draw_ball(surf, cam, x, y, R, oc, 2)
        pygame.draw.circle(surf, (255, 255, 255), (int(x + cam.L[0] * R * 0.30), int(y + cam.L[1] * R * 0.30)),
                           max(2, int(R * 0.28)))
    elif p.kind == "bolt":
        gq = cam.proj(p.x, GROUND, 0.0)
        gx, gy_ = int(gq[0]), int(gq[1])
        if p.t < 36:
            if (p.t // 3) % 2 == 0:
                pts = []
                for i in range(20):
                    a = i * 2.0 * math.pi / 20
                    pq = cam.proj(p.x + math.cos(a) * 38, GROUND - 4, math.sin(a) * 38)
                    pts.append((int(pq[0]), int(pq[1])))
                pygame.draw.lines(surf, (255, 240, 100), True, pts, 3)
            for yy in range(0, GROUND, 26):
                a = cam.proj(p.x, yy, 0.0)
                b = cam.proj(p.x, yy + 8, 0.0)
                pygame.draw.line(surf, (255, 245, 170), (int(a[0]), int(a[1])), (int(b[0]), int(b[1])), 2)
        elif p.zig:
            w = max(3, 14 - (p.t - 36))
            pts = []
            for zp in p.zig:
                zq = cam.proj(zp[0], zp[1], 0.0)
                pts.append((int(zq[0]), int(zq[1])))
            if len(pts) >= 2:
                pygame.draw.lines(surf, (255, 230, 80), False, pts, int((w + 6) * s))
                pygame.draw.lines(surf, (255, 255, 255), False, pts, max(2, int((w - 2) * s)))
            rr = max(4, int((30 - (p.t - 36)) * s))
            ell(surf, (255, 240, 120), gx, gy_, rr, max(2, int(rr * 0.4)))


def _ice_shard(surf, cam, x, y, sg, nose, tail, wy, wz, base):
    N = (x + sg * nose, y, 0.0)
    T = (x - sg * tail, y, 0.0)
    xm = x + sg * 4
    ring = [(xm, y - wy, 0.0), (xm, y, -wz), (xm, y + wy, 0.0), (xm, y, wz)]
    faces = []
    for k in range(4):
        a, b = ring[k], ring[(k + 1) % 4]
        faces.append((N, a, b))
        faces.append((T, b, a))
    L = cam.L
    out = []
    for tri in faces:
        pq = [cam.proj(v[0], v[1], v[2]) for v in tri]
        cr = [cam.rot(v[0], v[1], v[2]) for v in tri]
        ax, ay, az = cr[1][0] - cr[0][0], cr[1][1] - cr[0][1], cr[1][2] - cr[0][2]
        bx, by, bz = cr[2][0] - cr[0][0], cr[2][1] - cr[0][1], cr[2][2] - cr[0][2]
        nx, ny, nz = ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx
        nl = math.sqrt(nx * nx + ny * ny + nz * nz) or 1.0
        out.append((sum(c_[2] for c_ in cr) / 3.0, nx / nl, ny / nl, nz / nl, pq))
    out.sort(key=lambda t: -t[0])
    for _, nx, ny, nz, pq in out:
        I = nx * L[0] + ny * L[1] + nz * L[2]
        if nz > 0:              # kameraya bakan yüz (sarım yönüne göre)
            I = -I
        pts = [(int(v[0]), int(v[1])) for v in pq]
        pygame.draw.polygon(surf, shade(base, I), pts)
        pygame.draw.polygon(surf, (255, 255, 255), pts, 2)


# ----------------------------------------------------------------------------
# SAHNELER
# ----------------------------------------------------------------------------
THEMES = [
    dict(name="Dojo Çatısı", sky=((255, 150, 90), (60, 40, 90)), body=((255, 235, 190), 0.78, 90, 46),
         m1=(90, 50, 90), m2=(60, 35, 75), ground=((120, 70, 60), (60, 35, 40)), deco="pagoda"),
    dict(name="Kar Dağı", sky=((190, 225, 255), (90, 120, 190)), body=((255, 255, 255), 0.2, 80, 38),
         m1=(200, 220, 245), m2=(150, 175, 215), ground=((235, 240, 250), (150, 170, 205)), deco="pines"),
    dict(name="Gece Şehri", sky=((15, 10, 45), (90, 40, 110)), body=((250, 245, 200), 0.7, 85, 34),
         m1=(30, 22, 62), m2=(20, 14, 46), ground=((60, 60, 80), (25, 25, 40)), deco="city"),
    dict(name="Çöl Kalesi", sky=((255, 210, 120), (240, 120, 80)), body=((255, 250, 220), 0.5, 120, 52),
         m1=(200, 120, 70), m2=(160, 90, 60), ground=((225, 175, 110), (150, 100, 65)), deco="dunes"),
    dict(name="Boss Arenası", sky=((50, 6, 22), (150, 28, 40)), body=((255, 120, 70), 0.5, 96, 62),
         m1=(70, 14, 34), m2=(42, 8, 26), ground=((92, 30, 38), (30, 8, 18)), deco="boss"),
]


def build_bg(VW, theme):
    """Menü/seçim ekranları için sahnenin varsayılan kameradan tek karelik görüntüsü."""
    st = Stage(VW, theme)
    img = pygame.Surface((VW, VH))
    st.draw(img, Cam(VW), False)
    return img


# ----------------------------------------------------------------------------
# 3B SAHNE: paralaks arka plan katmanları + perspektifli zemin + 3B dekor nesneleri
# ----------------------------------------------------------------------------
STAGE_H = 300           # arka plan katmanlarında zeminin arka kenarına denk gelen taban çizgisi
ZBACK = 520.0           # zemin derinliği (kameradan uzağa)
ZFRONT = -600.0         # zemin derinliği (kameraya doğru)
_glow = {}


def _fast(s, alpha):
    """Ekran biçimine çevir: blit çok daha hızlı olur (mümkün değilse olduğu gibi bırak)."""
    try:
        return s.convert_alpha() if alpha else s.convert()
    except Exception:
        return s


def glow(surf, x, y, r, color, alpha=70):
    r = int(r)
    if r < 3:
        return
    key = (r // 3 * 3, color, alpha)
    img = _glow.get(key)
    if img is None:
        if len(_glow) > 40:
            _glow.clear()
        rr = key[0]
        img = pygame.Surface((rr * 2, rr * 2), pygame.SRCALPHA)
        for i in range(4):
            a = int(alpha * (i + 1) / 4.0)
            pygame.draw.circle(img, (color[0], color[1], color[2], a), (rr, rr), int(rr * (1.0 - i * 0.24)))
        _glow[key] = img
    surf.blit(img, (int(x - img.get_width() // 2), int(y - img.get_height() // 2)))


def _pj(cam, p):
    return (p, cam.proj(p[0], p[1], p[2]))


def _column(surf, cam, x, z, hgt, r1, r2, base, n=6):
    a = (x, GROUND, z)
    b = (x, GROUND - hgt, z)
    loft(surf, cam, _pj(cam, a), _pj(cam, b), (1.0, 0.0, 0.0), (0.0, 0.0, 1.0),
         r1, r1, r2, r2, base, True, n)


def _cone(surf, cam, x, y0, y1, z, r0, r1, base, n=6):
    limb(surf, cam, _pj(cam, (x, y0, z)), _pj(cam, (x, y1, z)), r0, r1, base, (1.0, 0.0, 0.0), None, n, False)


# ----------------------------------------------------------------------------
# CANLI ARKA PLAN: seyirci tribünü, yoldaki araçlar, gökyüzü hareketleri
#   Seyirci ve araçlar bir kez çizilip hazır resim olarak saklanır (telefonu yormaz).
# ----------------------------------------------------------------------------
SKIN_TONES = ((245, 205, 170), (225, 170, 130), (190, 135, 100), (140, 95, 70), (250, 220, 190))
SHIRTS = ((220, 60, 60), (60, 130, 220), (240, 190, 50), (70, 170, 90), (170, 90, 210),
          (240, 130, 40), (235, 235, 235), (50, 180, 190), (235, 100, 160), (80, 80, 110))
HAIRS = ((30, 22, 20), (90, 55, 30), (200, 160, 80), (160, 60, 35), (200, 200, 205))
SEG_W = 120             # tribün parçasının genişliği
SEG_H = 82


def _crowd_segment(seed, frame, cheer, haze):
    """4 adımlı animasyonun tek karesi: 3 sıra seyirci + tribün + bariyer."""
    rnd = random.Random(seed)
    img = pygame.Surface((SEG_W, SEG_H), pygame.SRCALPHA)
    for row, (by, fade) in enumerate(((36, 0.42), (51, 0.28), (66, 0.14))):
        pygame.draw.rect(img, mix((58, 46, 70), haze, fade), (0, by - 4, SEG_W, SEG_H - by + 4))
        pygame.draw.line(img, mix((110, 96, 128), haze, fade), (0, by - 4), (SEG_W, by - 4), 2)
        for i in range(6):
            x = 10 + i * 20 + (5 if row == 1 else 0) + rnd.randint(-3, 3)
            shirt = mix(rnd.choice(SHIRTS), haze, fade)
            skin = mix(rnd.choice(SKIN_TONES), haze, fade)
            hair = mix(rnd.choice(HAIRS), haze, fade)
            phase = rnd.randint(0, 3)
            kind = rnd.random()
            k = (frame + phase) % 4
            bob = (0, 3, 6, 3)[k] if cheer else (0, 0, 2, 1)[k]
            y = by - bob
            pygame.draw.ellipse(img, shirt, (x - 8, y - 9, 16, 24))
            up = cheer or (kind < 0.12 and k < 2)
            for sg in (-1, 1):
                if up:
                    hx, hy = x + sg * (10 + (k % 2) * 2), y - 20 + (k % 2) * 3
                else:
                    hx, hy = x + sg * 8, y + 5
                pygame.draw.line(img, shirt, (x + sg * 6, y - 4), (hx, hy), 4)
                pygame.draw.circle(img, skin, (hx, hy), 2)
            pygame.draw.circle(img, hair, (x, y - 15), 7)
            pygame.draw.circle(img, skin, (x, y - 13), 6)
            pygame.draw.circle(img, (30, 20, 30), (x - 2, y - 14), 1)
            pygame.draw.circle(img, (30, 20, 30), (x + 2, y - 14), 1)
            if cheer:
                pygame.draw.circle(img, (90, 30, 40), (x, y - 10), 2)
            if kind > 0.93:                     # bayrak sallayan taraftar
                flag = mix(rnd.choice(SHIRTS), haze, fade * 0.5)
                tip = (x + 9 + (-3, 0, 3, 0)[k], y - 30)
                pygame.draw.line(img, (220, 220, 220), (x + 6, y - 4), tip, 2)
                pygame.draw.polygon(img, flag, [tip, (tip[0] + 18, tip[1] + 3 + (k % 2) * 3),
                                                (tip[0] + 2, tip[1] + 11)])
    # ön bariyer + renkli pankart
    pygame.draw.rect(img, (34, 26, 46), (0, 68, SEG_W, 14))
    pygame.draw.rect(img, rnd.choice(SHIRTS), (8, 71, SEG_W - 16, 8))
    for i in range(5):
        pygame.draw.rect(img, (250, 250, 250), (16 + i * 20, 74, 10, 2))
    pygame.draw.line(img, (230, 200, 80), (0, 68), (SEG_W, 68), 2)
    return _fast(img, True)


def _wheel(img, x, y, r):
    pygame.draw.circle(img, (15, 12, 20), (x, y), r)
    pygame.draw.circle(img, (170, 170, 185), (x, y), max(2, r // 2))


def _vehicle(kind, color):
    """Sağa giden aracın resmi."""
    img = pygame.Surface((124, 52), pygame.SRCALPHA)
    ol = OUTLINE
    glass = (170, 225, 255)
    dark = mix(color, (0, 0, 0), 0.35)
    if kind == "bus":
        pygame.draw.rect(img, ol, (6, 6, 112, 38))
        pygame.draw.rect(img, color, (8, 8, 108, 34))
        for i in range(5):
            pygame.draw.rect(img, glass, (14 + i * 20, 13, 14, 12))
        pygame.draw.rect(img, dark, (8, 31, 108, 5))
        wheels = (28, 96)
    elif kind == "truck":
        pygame.draw.rect(img, ol, (4, 6, 76, 36))
        pygame.draw.rect(img, color, (6, 8, 72, 32))
        for i in range(4):
            pygame.draw.line(img, dark, (18 + i * 16, 10), (18 + i * 16, 38), 3)
        pygame.draw.polygon(img, ol, [(82, 16), (104, 16), (118, 30), (118, 42), (82, 42)])
        pygame.draw.polygon(img, dark, [(84, 18), (103, 18), (116, 31), (116, 40), (84, 40)])
        pygame.draw.polygon(img, glass, [(90, 21), (102, 21), (110, 30), (90, 30)])
        wheels = (22, 48, 102)
    elif kind == "jeep":
        pygame.draw.rect(img, ol, (20, 24, 82, 19))
        pygame.draw.rect(img, color, (22, 26, 78, 15))
        pygame.draw.lines(img, ol, False, [(38, 26), (44, 9), (72, 9), (82, 26)], 4)
        pygame.draw.circle(img, (235, 190, 150), (57, 19), 6)
        pygame.draw.rect(img, dark, (12, 22, 10, 16))
        wheels = (38, 86)
    else:                                       # otomobil / taksi / polis
        pygame.draw.polygon(img, ol, [(32, 27), (44, 11), (78, 11), (94, 27)])
        pygame.draw.polygon(img, color, [(35, 27), (45, 14), (76, 14), (90, 27)])
        pygame.draw.polygon(img, glass, [(41, 26), (48, 17), (59, 17), (59, 26)])
        pygame.draw.polygon(img, glass, [(64, 17), (74, 17), (84, 26), (64, 26)])
        pygame.draw.rect(img, ol, (14, 25, 96, 18))
        pygame.draw.rect(img, color, (16, 27, 92, 14))
        pygame.draw.line(img, dark, (16, 35), (107, 35), 3)
        if kind == "taxi":
            pygame.draw.rect(img, (255, 240, 120), (55, 5, 14, 7))
            for i in range(11):
                pygame.draw.rect(img, ol, (20 + i * 8, 33, 4, 4))
        wheels = (34, 90)
    pygame.draw.rect(img, (255, 250, 190), (110, 30, 6, 5))
    pygame.draw.rect(img, (255, 60, 60), (8 if kind != "car" else 15, 30, 4, 5))
    for x in wheels:
        _wheel(img, x, 42, 8)
    return img


# her sahnenin araçları: (tür, renk)
FLEET = (
    (("car", (215, 55, 55)), ("bus", (240, 170, 40)), ("car", (70, 140, 220)), ("truck", (90, 160, 90))),
    (("bus", (200, 50, 60)), ("truck", (60, 110, 190)), ("jeep", (230, 140, 40)), ("car", (60, 160, 120))),
    (("taxi", (250, 200, 30)), ("police", (235, 235, 245)), ("bus", (150, 80, 210)), ("car", (40, 190, 200))),
    (("jeep", (170, 130, 70)), ("truck", (200, 90, 50)), ("jeep", (100, 130, 80)), ("car", (240, 235, 220))),
    (("truck", (80, 30, 45)), ("jeep", (60, 45, 70)), ("car", (130, 25, 30)), ("truck", (50, 40, 50))),
)


class Life(object):
    def __init__(self, VW, theme_i, haze):
        self.VW = VW
        self.i = theme_i
        haze = mix(haze, (40, 30, 60), 0.35)
        self.crowd = [[[_crowd_segment(theme_i * 31 + v, fr, ch, haze) for fr in range(4)]
                       for ch in (False, True)] for v in range(3)]
        self.cars = []
        for kind, colr in FLEET[theme_i]:
            right = _vehicle(kind, colr)
            self.cars.append((kind, _fast(right, True),
                              _fast(pygame.transform.flip(right, True, False), True)))

    def draw(self, surf, cam, yb, t, hype):
        self.sky(surf, cam, yb, t, hype)
        self.road(surf, cam, yb, t)
        self.stands(surf, cam, t, hype)

    # --- gökyüzü -------------------------------------------------------------
    def sky(self, surf, cam, yb, t, hype):
        VW = self.VW
        i = self.i
        shift = -cam.tx * 0.12 - cam.yaw * 120
        if i in (0, 3):                         # sıcak hava balonları
            for k, colr in enumerate(((230, 60, 70), (60, 150, 230))):
                x = int((t * (0.25 + 0.1 * k) + k * VW * 0.6 + shift) % (VW + 160)) - 80
                y = int(yb - 172 + k * 26 + math.sin(t * 0.02 + k * 2) * 7)
                pygame.draw.circle(surf, OUTLINE, (x, y), 24)
                pygame.draw.circle(surf, colr, (x, y), 22)
                pygame.draw.ellipse(surf, (255, 225, 90), (x - 8, y - 22, 16, 44))
                pygame.draw.line(surf, OUTLINE, (x - 13, y + 17), (x - 5, y + 34), 1)
                pygame.draw.line(surf, OUTLINE, (x + 13, y + 17), (x + 5, y + 34), 1)
                pygame.draw.rect(surf, (120, 75, 40), (x - 6, y + 33, 12, 9))
        elif i == 1:                            # uçak + duman izi
            x = int((t * 1.3 + shift) % (VW + 500)) - 120
            y = int(yb - 168)
            pygame.draw.line(surf, (255, 255, 255), (x - 100, y + 2), (x - 22, y + 2), 2)
            pygame.draw.ellipse(surf, (240, 245, 255), (x - 22, y - 5, 48, 12))
            pygame.draw.polygon(surf, (215, 60, 60), [(x - 20, y), (x - 26, y - 14), (x - 10, y - 2)])
            pygame.draw.polygon(surf, (150, 165, 190), [(x - 4, y + 2), (x - 14, y + 18), (x + 10, y + 3)])
        elif i == 2:                            # helikopter + projektörler
            for k in range(2):
                bx = int(VW * (0.22 + 0.56 * k) + shift)
                tx = int(bx + math.sin(t * 0.017 + k * 2.5) * 190)
                for off in (-18, 0, 18):
                    pygame.draw.line(surf, (105, 90, 160), (bx, yb - 60), (tx + off, yb - 215), 2)
            x = int((t * 0.9 + shift) % (VW + 240)) - 120
            y = int(yb - 165 + math.sin(t * 0.04) * 5)
            pygame.draw.line(surf, (12, 8, 20), (x - 38, y - 2), (x - 10, y), 4)
            pygame.draw.ellipse(surf, (12, 8, 20), (x - 16, y - 9, 38, 20))
            pygame.draw.ellipse(surf, (150, 210, 255), (x + 6, y - 5, 12, 9))
            r = 30 if (t // 3) % 2 else 14
            pygame.draw.line(surf, (200, 200, 215), (x - r, y - 14), (x + r, y - 14), 2)
            pygame.draw.circle(surf, (255, 50, 50) if (t // 20) % 2 else (90, 20, 20), (x - 38, y - 2), 3)
        else:                                   # yarasa sürüsü
            for k in range(9):
                x = int((t * (1.4 + (k % 3) * 0.3) + k * 137 + shift) % (VW + 100)) - 50
                y = int(yb - 185 + (k % 4) * 22 + math.sin(t * 0.05 + k) * 9)
                w = int(math.sin(t * 0.35 + k) * 7)
                pygame.draw.polygon(surf, (12, 2, 10), [(x - 13, y - w), (x - 4, y + 2), (x, y - 3),
                                                        (x + 4, y + 2), (x + 13, y - w), (x, y + 6)])
        if hype > 90 and i != 4:                # büyük anlarda havai fişek
            for k in range(3):
                age = (t + k * 17) % 50
                rnd = random.Random((t + k * 17) // 50 * 7 + k)
                x = rnd.randint(80, VW - 80)
                y = rnd.randint(int(yb - 200), int(yb - 130))
                colr = rnd.choice(CONFETTI)
                for j in range(12):
                    a = j * math.pi / 6
                    d = 6 + age * 1.3
                    px = x + math.cos(a) * d
                    py = y + math.sin(a) * d + age * age * 0.008
                    pygame.draw.circle(surf, colr, (int(px), int(py)), max(1, 4 - age // 14))

    # --- araçlar ---------------------------------------------------------------
    def road(self, surf, cam, yb, t):
        VW = self.VW
        deck = yb - 68
        pygame.draw.rect(surf, (44, 36, 58), (0, deck, VW, 14))
        pygame.draw.line(surf, (150, 140, 170), (0, deck), (VW, deck), 2)
        off = int(cam.tx * 0.6)
        for x in range(-(off % 46), VW, 46):
            pygame.draw.rect(surf, (230, 215, 130), (x, deck + 5, 18, 3))
        n = len(self.cars)
        loop = VW + 320
        for k in range(n):
            kind, right, left = self.cars[k]
            if k % 2 == 0:                      # sağa gidenler
                x = (k * loop // n + t * 2.1 - off) % loop - 160
                img = right
            else:                               # sola gidenler
                x = (k * loop // n - t * 1.6 - off) % loop - 160
                img = left
            x = int(x)
            y = int(deck - 45 + (1 if (t // 6 + k) % 2 else 0))
            surf.blit(img, (x, y))
            if kind == "police":
                pygame.draw.circle(surf, (255, 40, 40) if (t // 8) % 2 else (40, 90, 255), (x + 62, y + 9), 5)
            elif self.i == 4:                   # Boss sahnesinde araçlardan alev çıkar
                fx = x + (4 if img is right else 120)
                pygame.draw.circle(surf, (255, 120, 30), (fx, y + 33), 4 + (t // 3 + k) % 4)
                pygame.draw.circle(surf, (255, 220, 90), (fx, y + 33), 3)

    # --- seyirciler --------------------------------------------------------
    def stands(self, surf, cam, t, hype):
        VW = self.VW
        cheer = 1 if hype > 0 else 0
        speed = 5 if cheer else 14
        x = -840
        n = 0
        while x < VW + 840:
            q = cam.proj(x + SEG_W // 2, GROUND, ZBACK)
            if -SEG_W < q[0] < VW + SEG_W:
                v = n % 3
                fr = (t // speed + n) % 4 if QUAL[0] > 0 else 0
                surf.blit(self.crowd[v][cheer][fr], (int(q[0]) - SEG_W // 2, int(q[1]) - SEG_H + 3))
                # fotoğraf flaşları
                if QUAL[0] > 0 and (t // 4 + n * 13) % (9 if cheer else 47) == 0:
                    px = int(q[0]) - 45 + (t // 4 * 37 + n * 29) % 90
                    py = int(q[1]) - 58 + (t // 4 * 11) % 30
                    pygame.draw.line(surf, (255, 255, 255), (px - 5, py), (px + 5, py), 2)
                    pygame.draw.line(surf, (255, 255, 255), (px, py - 5), (px, py + 5), 2)
            x += SEG_W
            n += 1


class Stage(object):
    def __init__(self, VW, theme):
        self.VW = VW
        self.theme = theme
        th = THEMES[4] if theme == BOSS_THEME else THEMES[theme % NORMAL_THEMES]
        self.th = th
        deco = th["deco"]
        self.deco = deco
        MG = int(VW * 0.36)
        self.MG = MG
        WW = VW + 2 * MG
        H = STAGE_H
        rnd = random.Random(theme * 77 + 5)

        def X(v):
            return MG + v

        def layer():
            return pygame.Surface((WW, VH), pygame.SRCALPHA)

        # gökyüzü + güneş/ay
        sky = pygame.Surface((WW, VH))
        top, bot = th["sky"]
        for y in range(VH):
            sky_c = mix(top, bot, min(1.0, y / float(H)))
            pygame.draw.line(sky, sky_c, (0, y), (WW, y))
        bc, bx, by, br = th["body"]
        pygame.draw.circle(sky, mix(bc, top, 0.5), (X(int(VW * bx)), by), br + 14)
        pygame.draw.circle(sky, bc, (X(int(VW * bx)), by), br)
        if theme == 2:
            for _ in range(90):
                pygame.draw.circle(sky, (255, 255, 255), (rnd.randint(0, WW), rnd.randint(0, 200)),
                                   rnd.choice((1, 1, 2)))
        # dağlar
        lm2 = layer()
        lm1 = layer()
        for lay, colr, base, amp in ((lm2, th["m2"], H - 25, 120), (lm1, th["m1"], H - 4, 85)):
            pts = [(0, H + 80)]
            x = 0
            while x <= WW + 60:
                pts.append((x, base - rnd.randint(20, amp)))
                x += rnd.randint(50, 110)
            pts.append((WW, H + 80))
            pygame.draw.polygon(lay, colr, pts)
        # dekor
        ld = layer()
        dark = mix(th["m1"], (0, 0, 0), 0.45)
        if deco == "pagoda":
            for cx in (X(int(VW * 0.12)), X(int(VW * 0.88))):
                for i in range(4):
                    w = 120 - i * 22
                    y = H - 14 - i * 40
                    pygame.draw.polygon(ld, (170, 40, 40), [(cx - w // 2 - 14, y), (cx + w // 2 + 14, y),
                                                            (cx + w // 2 - 6, y - 22), (cx - w // 2 + 6, y - 22)])
                    pygame.draw.rect(ld, (90, 30, 30), (cx - w // 2 + 8, y, w - 16, 18))
        elif deco == "pines":
            for _ in range(18):
                cx = rnd.randint(0, WW)
                h = rnd.randint(70, 130)
                for i in range(3):
                    pygame.draw.polygon(ld, (40, 90, 80), [(cx - 30 + i * 6, H - 6 - i * h // 3),
                                                           (cx + 30 - i * 6, H - 6 - i * h // 3),
                                                           (cx, H - 6 - (i + 1) * h // 2)])
        elif deco == "city":
            x = 0
            while x < WW:
                w = rnd.randint(40, 90)
                h = rnd.randint(90, 230)
                pygame.draw.rect(ld, (28, 20, 56), (x, H - h, w, h + 20))
                for wy in range(H - h + 10, H - 14, 18):
                    for wx in range(x + 7, x + w - 8, 14):
                        if rnd.random() < 0.45:
                            pygame.draw.rect(ld, (255, 220, 110), (wx, wy, 6, 8))
                x += w + rnd.randint(0, 8)
        elif deco == "boss":
            for _ in range(10):
                cx = rnd.randint(0, WW)
                w = rnd.randint(30, 60)
                h = rnd.randint(110, 250)
                pygame.draw.polygon(ld, mix(th["m2"], (0, 0, 0), 0.4),
                                    [(cx - w, H + 10), (cx - w // 3, H - h),
                                     (cx + w // 4, int(H - h * 0.82)), (cx + w, H + 10)])
        else:
            for _ in range(4):
                cx = rnd.randint(0, WW)
                pygame.draw.ellipse(ld, mix(th["m1"], (255, 220, 150), 0.3), (cx - 200, H - 40, 400, 120))
            for cx in (X(int(VW * 0.1)), X(int(VW * 0.9))):
                pygame.draw.rect(ld, (150, 100, 70), (cx - 40, H - 120, 80, 140))
                for k in range(4):
                    pygame.draw.rect(ld, (150, 100, 70), (cx - 40 + k * 22, H - 136, 14, 18))
        self.WW = WW
        self.top_c = th["sky"][0]
        self.life = Life(VW, 4 if theme == BOSS_THEME else theme % NORMAL_THEMES, th["sky"][1])
        self.layers = ((_fast(sky, False), 0.08), (_fast(lm2, True), 0.22),
                       (_fast(lm1, True), 0.38), (_fast(ld, True), 0.55))
        self.flat = None
        # zemin
        g1, g2 = th["ground"]
        fl = pygame.Surface((VW, VH))
        span = float(VH - 180)
        for y in range(VH):
            pygame.draw.line(fl, mix(g1, g2, min(1.0, y / span)), (0, y), (VW, y))
        self.floor = _fast(fl, False)
        self.line_c = mix(g2, (255, 255, 255), 0.16 if deco != "pines" else 0.30)
        self.ring_c = mix(g1, (255, 255, 255), 0.45)
        self.lava = []
        if deco == "boss":      # zeminde parlayan lav çatlakları (dünya koordinatında)
            for _ in range(9):
                x = rnd.randint(-100, VW + 100)
                z = rnd.randint(-380, 380)
                pts = [(x, z)]
                for _k in range(5):
                    x += rnd.randint(-46, 46)
                    z += rnd.randint(-46, 46)
                    pts.append((x, z))
                self.lava.append(pts)

    def _make_flat(self):
        f = pygame.Surface((self.WW, STAGE_H + 90 + 40))
        f.fill(self.top_c)
        f.blit(self.layers[0][0], (0, 40), (0, 0, self.WW, STAGE_H + 90))
        for img, k in self.layers[1:]:
            f.blit(img, (0, 40 + STAGE_H - 260), (0, STAGE_H - 260, self.WW, 340))
        return _fast(f, False)

    # --- çizim -------------------------------------------------------------------
    def draw(self, surf, cam, props=True, t=0, hype=0):
        VW = self.VW
        MG = self.MG
        yb = int(cam.proj(cam.tx, GROUND, ZBACK)[1])
        yo = yb - STAGE_H
        dx = -(cam.tx - VW / 2.0)
        yw = math.tan(clamp(cam.yaw, -0.9, 0.9)) * cam.f * 0.9
        if QUAL[0] >= 2:         # yüksek: 4 katman, farklı hızda kayar (paralaks)
            if yo > 0:
                surf.fill(self.top_c, (0, 0, VW, yo))
            sx = clamp((dx + yw) * 0.08, -MG, MG)
            surf.blit(self.layers[0][0], (int(-MG + sx), yo), (0, 0, self.WW, STAGE_H + 30))
            for img, k in self.layers[1:]:
                sx = clamp((dx + yw) * k, -MG, MG)
                surf.blit(img, (int(-MG + sx), yo + STAGE_H - 260), (0, STAGE_H - 260, self.WW, 340))
        else:                    # düşük/orta: tek önceden birleştirilmiş katman (çok daha hızlı)
            if self.flat is None:
                self.flat = self._make_flat()
            sx = clamp((dx + yw) * 0.3, -MG, MG)
            surf.blit(self.flat, (int(-MG + sx), yo - 40))
        self.life.draw(surf, cam, yb, t, hype)
        h = VH - yb
        if h > 0:
            surf.blit(self.floor, (0, yb), (0, 0, VW, h))
        # zemin ızgarası: sabit-x çizgileri (derinliğe uzanır) ve sabit-z çizgileri
        lc = self.line_c
        xs = -1500
        while xs <= VW + 1500:
            a = cam.proj(xs, GROUND, ZBACK)
            b = cam.proj(xs, GROUND, ZFRONT)
            if not ((a[0] < -150 and b[0] < -150) or (a[0] > VW + 150 and b[0] > VW + 150)):
                pygame.draw.line(surf, lc, (int(a[0]), int(a[1])), (int(b[0]), int(b[1])), 1)
            xs += 120
        z = ZFRONT
        xl = cam.tx - 1800
        xr = cam.tx + 1800
        while z <= ZBACK:
            a = cam.proj(xl, GROUND, z)
            b = cam.proj(xr, GROUND, z)
            wd = 2 if z < -120 else 1
            pygame.draw.line(surf, lc, (int(a[0]), int(a[1])), (int(b[0]), int(b[1])), wd)
            z += 90
        # lav çatlakları
        for pts in self.lava:
            pp = [cam.proj(px, GROUND, pz) for px, pz in pts]
            ip_ = [(int(q[0]), int(q[1])) for q in pp]
            pygame.draw.lines(surf, (255, 120, 40), False, ip_, max(2, int(4 * pp[0][2])))
            pygame.draw.lines(surf, (255, 215, 90), False, ip_, 1)
        # dövüş şeridi (arena sınırı)
        ring = []
        for px, pz in ((PAD - 34, -92), (VW - PAD + 34, -92), (VW - PAD + 34, 92), (PAD - 34, 92)):
            q = cam.proj(px, GROUND, pz)
            ring.append((int(q[0]), int(q[1])))
        pygame.draw.lines(surf, self.ring_c, True, ring, 3)
        if props:
            self.draw_props(surf, cam)

    def draw_props(self, surf, cam):
        deco = self.deco
        for sg, x in ((0, PAD + 2), (1, self.VW - PAD - 2)):
            z = 150
            if deco == "pagoda":
                _column(surf, cam, x, z, 170, 15, 13, (160, 42, 42), 6)
                _column(surf, cam, x, z - 0, 12, 24, 24, (80, 28, 28), 4)
                q = cam.proj(x + (34 if sg == 0 else -34), GROUND - 118, z)
                glow(surf, q[0], q[1], 40 * q[2], (255, 190, 90), 90)
                draw_ball(surf, cam, q[0], q[1], 11 * q[2], (255, 215, 120), 2)
            elif deco == "pines":
                _column(surf, cam, x, 230, 34, 7, 6, (95, 62, 40), 5)
                _cone(surf, cam, x, GROUND - 24, GROUND - 100, 230, 40, 2, (40, 100, 84), 6)
                _cone(surf, cam, x, GROUND - 66, GROUND - 140, 230, 31, 2, (46, 112, 94), 6)
                _cone(surf, cam, x, GROUND - 106, GROUND - 176, 230, 22, 2, (226, 238, 250), 6)
            elif deco == "city":
                _column(surf, cam, x, z, 200, 5, 4, (74, 74, 96), 5)
                q = cam.proj(x, GROUND - 208, z)
                glow(surf, q[0], q[1], 54 * q[2], (255, 230, 140), 90)
                draw_ball(surf, cam, q[0], q[1], 11 * q[2], (255, 238, 160), 2)
            elif deco == "boss":
                _cone(surf, cam, x, GROUND, GROUND - 200, 200, 26, 2, (52, 14, 34), 5)
                q = cam.proj(x, GROUND - 196, 200)
                glow(surf, q[0], q[1], 38 * q[2], (255, 130, 50), 90)
                draw_ball(surf, cam, q[0], q[1], 5 * q[2], (255, 200, 100), 1)
            else:
                _column(surf, cam, x, z, 140, 22, 19, (208, 158, 108), 8)
                _column(surf, cam, x, z - 0, 12, 28, 28, (190, 140, 95), 8)


# ----------------------------------------------------------------------------
# DÜNYA TURU: her dövüşçünün ülkesi, kodla çizilen harita ve uçak
# ----------------------------------------------------------------------------
# id: (ülke adı TR/EN/RU, boylam, enlem)
COUNTRY = {
    "blaze": (("MEKSİKA", "MEXICO", "МЕКСИКА"), -102, 23),
    "frost": (("RUSYA", "RUSSIA", "РОССИЯ"), 75, 62),
    "volt": (("AMERİKA", "USA", "США"), -90, 40),
    "typhoon": (("TÜRKİYE", "TÜRKİYE", "ТУРЦИЯ"), 35, 39),
    "shadow": (("ÇİN", "CHINA", "КИТАЙ"), 104, 35),
    "venom": (("BREZİLYA", "BRAZIL", "БРАЗИЛИЯ"), -52, -10),
    "rocky": (("AVUSTRALYA", "AUSTRALIA", "АВСТРАЛИЯ"), 134, -25),
    "ronin": (("JAPONYA", "JAPAN", "ЯПОНИЯ"), 138, 37),
    "nova": (("HİNDİSTAN", "INDIA", "ИНДИЯ"), 79, 22),
    "phoenix": (("MISIR", "EGYPT", "ЕГИПЕТ"), 30, 26),
    "vorex": (("ANTARKTİKA", "ANTARCTICA", "АНТАРКТИДА"), 20, -77),
}

# kıtaların kaba hatları (boylam, enlem)
LANDS = (
    # Kuzey Amerika
    ((-168, 66), (-156, 71), (-125, 70), (-95, 72), (-80, 68), (-95, 60), (-82, 55), (-78, 62),
     (-64, 60), (-55, 52), (-66, 45), (-70, 42), (-76, 35), (-81, 31), (-80, 25), (-84, 30),
     (-97, 28), (-97, 21), (-87, 21), (-83, 10), (-78, 8), (-86, 12), (-95, 16), (-105, 20),
     (-110, 24), (-117, 33), (-124, 40), (-124, 48), (-135, 58), (-152, 60), (-165, 55)),
    # Grönland
    ((-52, 60), (-42, 60), (-22, 70), (-20, 80), (-60, 82), (-68, 76), (-55, 70)),
    # Güney Amerika
    ((-78, 8), (-62, 10), (-50, 0), (-35, -6), (-39, -15), (-48, -26), (-58, -35), (-65, -42),
     (-68, -55), (-74, -50), (-71, -30), (-70, -18), (-81, -5)),
    # Afrika
    ((-17, 15), (-10, 30), (-6, 36), (10, 37), (20, 31), (32, 31), (43, 12), (51, 12), (40, -3),
     (40, -15), (33, -26), (20, -35), (17, -29), (12, -17), (9, 4), (-8, 4)),
    # Avrupa + Asya
    ((-10, 36), (-9, 43), (-1, 44), (-5, 48), (8, 54), (8, 58), (5, 62), (18, 70), (40, 68),
     (70, 73), (105, 78), (140, 73), (180, 69), (180, 65), (163, 60), (156, 51), (156, 60),
     (140, 54), (135, 44), (129, 35), (122, 40), (122, 30), (108, 20), (106, 9), (100, 14),
     (104, 1), (98, 8), (94, 18), (88, 22), (80, 15), (77, 8), (72, 21), (66, 25), (57, 25),
     (50, 30), (48, 30), (56, 24), (59, 22), (52, 16), (43, 13), (35, 28), (36, 36), (27, 37),
     (26, 40), (23, 37), (19, 42), (13, 45), (18, 40), (16, 38), (10, 44), (3, 43), (0, 39),
     (-5, 36)),
    # Britanya
    ((-5, 50), (1, 51), (-2, 56), (-3, 58), (-6, 56), (-3, 53)),
    # Japonya
    ((130, 31), (136, 34), (141, 36), (142, 40), (145, 44), (140, 42), (137, 37), (131, 34)),
    # Endonezya / Yeni Gine
    ((95, 5), (106, -6), (104, -2)),
    ((109, 1), (117, 7), (116, -3), (110, -3)),
    ((131, -1), (150, -6), (147, -10), (138, -8)),
    # Avustralya
    ((114, -22), (122, -17), (131, -12), (137, -12), (136, -16), (142, -11), (146, -19),
     (153, -28), (150, -37), (141, -38), (132, -32), (115, -34)),
    # Yeni Zelanda, Madagaskar
    ((173, -35), (178, -38), (168, -46), (166, -45), (174, -40)),
    ((44, -17), (50, -15), (47, -25), (44, -24)),
    # Antarktika
    ((-180, -78), (-120, -73), (-70, -68), (-58, -63), (-55, -72), (-30, -75), (0, -70),
     (50, -67), (100, -66), (150, -68), (180, -78), (180, -86), (-180, -86)),
)

TRAVEL_WAIT = 40        # kalkış öncesi (kare)
TRAVEL_FLY = 200        # uçuş
TRAVEL_LAND = 110       # varışta rakip kartı
RESULT_WAIT = 150       # "KAZANDIN" ekranı haritaya geçmeden önce


def map_pt(VW, lon, lat):
    return (10 + (lon + 180) / 360.0 * (VW - 20), 58 + (84 - lat) / 171.0 * 470)


def build_world(VW):
    img = pygame.Surface((VW, VH))
    for y in range(VH):
        pygame.draw.line(img, mix((20, 60, 120), (8, 22, 58), y / float(VH)), (0, y), (VW, y))
    for lon in range(-150, 180, 30):
        pygame.draw.line(img, (38, 80, 138), ip(map_pt(VW, lon, 84)), ip(map_pt(VW, lon, -87)), 1)
    for lat in (60, 30, 0, -30, -60):
        pygame.draw.line(img, (38, 80, 138), ip(map_pt(VW, -180, lat)), ip(map_pt(VW, 180, lat)), 1)
    for i, land in enumerate(LANDS):
        pts = [ip(map_pt(VW, lon, lat)) for lon, lat in land]
        ice = i == 1 or i == len(LANDS) - 1
        pygame.draw.polygon(img, (8, 24, 40), [(x + 4, y + 5) for x, y in pts])
        pygame.draw.polygon(img, (215, 232, 245) if ice else (88, 158, 92), pts)
        pygame.draw.polygon(img, (150, 180, 205) if ice else (190, 220, 130), pts, 2)
    return img


def draw_plane(surf, x, y, dx, dy, sc):
    """Burnu (dx, dy) yönüne bakan yolcu uçağı."""
    l = math.hypot(dx, dy) or 1.0
    dx, dy = dx / l, dy / l

    def pts(local, ox=0, oy=0):
        return [(int(x + ox + (a * dx - b * dy) * sc), int(y + oy + (a * dy + b * dx) * sc))
                for a, b in local]

    body = ((24, 0), (18, -4), (-18, -3), (-22, 0), (-18, 3), (18, 4))
    wings = ((6, -2), (-8, -24), (-13, -24), (-7, 0), (-13, 24), (-8, 24), (6, 2))
    tail = ((-14, -2), (-23, -11), (-26, -11), (-21, 0), (-26, 11), (-23, 11), (-14, 2))
    for part in (wings, body, tail):
        pygame.draw.polygon(surf, (6, 16, 36), pts(part, 8, 14))      # yerdeki gölge
    for part, col in ((wings, (225, 70, 70)), (tail, (225, 70, 70)), (body, (245, 248, 255))):
        p = pts(part)
        pygame.draw.polygon(surf, col, p)
        pygame.draw.polygon(surf, OUTLINE, p, 2)


# ----------------------------------------------------------------------------
# HUD VE MAÇ ÇİZİMİ
# ----------------------------------------------------------------------------
_flash_img = {}


# ----------------------------------------------------------------------------
# YÜZ PORTRELERİ (karakter seçme kartları için)
# ----------------------------------------------------------------------------
FACE = {"blaze": ("fierce", None), "frost": ("calm", "blush"), "volt": ("smirk", None),
        "typhoon": ("grin", "beard"), "shadow": ("cool", "mask"), "venom": ("smirk", "marks"),
        "rocky": ("angry", "scar"), "ronin": ("calm", "scar"), "nova": ("smile", "star"),
        "phoenix": ("wink", "marks")}


def draw_face(surf, cx, cy, r, c, blink=False):
    expr, extra = FACE.get(c["id"], ("calm", None))
    skin = c["skin"]
    hair = c["hair"]
    style = c["style"]
    ol = OUTLINE
    bcol = mix(hair, (0, 0, 0), 0.55)
    mc = (125, 40, 45)
    # --- arka saç ---
    if style == "spiky":
        for a_deg in (-165, -140, -115, -90, -65, -40, -15):
            a = math.radians(a_deg)
            tip = (cx + math.cos(a) * r * 1.5, cy + math.sin(a) * r * 1.5)
            b1 = (cx + math.cos(a - 0.38) * r * 0.95, cy + math.sin(a - 0.38) * r * 0.95)
            b2 = (cx + math.cos(a + 0.38) * r * 0.95, cy + math.sin(a + 0.38) * r * 0.95)
            pts = [ip(b1), ip(tip), ip(b2)]
            pygame.draw.polygon(surf, hair, pts)
            pygame.draw.polygon(surf, ol, pts, 2)
    if style == "pony":
        rect = (int(cx + r * 0.62), int(cy - r * 0.35), int(r * 0.7), int(r * 1.45))
        pygame.draw.ellipse(surf, ol, (rect[0] - 2, rect[1] - 2, rect[2] + 4, rect[3] + 4))
        pygame.draw.ellipse(surf, hair, rect)
    # --- kulaklar + yüz ---
    for sg in (-1, 1):
        e = (int(cx + sg * r * 0.97), int(cy + r * 0.12))
        pygame.draw.circle(surf, ol, e, int(r * 0.2) + 2)
        pygame.draw.circle(surf, skin, e, int(r * 0.2))
    pygame.draw.circle(surf, ol, (int(cx), int(cy)), int(r) + 2)
    pygame.draw.circle(surf, skin, (int(cx), int(cy)), int(r))
    # --- yüzün altına gelen ekstralar ---
    if extra == "beard":
        rect = (int(cx - r * 0.62), int(cy + r * 0.38), int(r * 1.24), int(r * 0.78))
        pygame.draw.ellipse(surf, ol, (rect[0] - 2, rect[1] - 2, rect[2] + 4, rect[3] + 4))
        pygame.draw.ellipse(surf, hair, rect)
    if extra == "blush":
        for sg in (-1, 1):
            pygame.draw.ellipse(surf, (255, 150, 165),
                                (int(cx + sg * r * 0.58 - r * 0.16), int(cy + r * 0.38),
                                 int(r * 0.32), int(r * 0.18)))
    if extra == "mask":
        a0 = math.asin(0.32)
        pts = []
        for i in range(13):
            a = a0 + (math.pi - 2 * a0) * i / 12.0
            pts.append(ip((cx + math.cos(a) * (r + 1), cy + math.sin(a) * (r + 1))))
        pygame.draw.polygon(surf, c["top"], pts)
        pygame.draw.polygon(surf, ol, pts, 2)
        pygame.draw.line(surf, c["color"], pts[-1], pts[0], 2)
    # --- saç (kâkül) ---
    if style != "bald":
        pts = []
        n = 14
        for i in range(n + 1):
            a = math.pi + math.pi * i / n
            pts.append((cx + math.cos(a) * (r + 2), cy + math.sin(a) * (r + 2)))
        m = 6
        for i in range(m + 1):
            x = cx + r * (1 - 2.0 * i / m) * 0.98
            yy = cy - 0.46 * r + (0.16 * r if i % 2 == 1 else 0)
            pts.append((x, yy))
        pts = [ip(p) for p in pts]
        pygame.draw.polygon(surf, hair, pts)
        pygame.draw.polygon(surf, ol, pts, 2)
    else:
        pygame.draw.arc(surf, mix(skin, (255, 255, 255), 0.5),
                        (int(cx - r * 0.7), int(cy - r * 0.8), int(r * 1.0), int(r * 0.8)),
                        1.9, 2.8, 3)
    # --- bandana ---
    if c["band"]:
        by_ = cy - 0.45 * r
        a_ = (int(cx - r * 0.97), int(by_))
        b_ = (int(cx + r * 0.97), int(by_))
        pygame.draw.line(surf, ol, a_, b_, int(r * 0.24) + 4)
        pygame.draw.line(surf, c["band"], a_, b_, int(r * 0.24))
        for off in (0, 6):
            e1 = (int(cx + r * 1.0 + 8 + off), int(by_ + 6 + off))
            pygame.draw.line(surf, ol, b_, e1, 5)
            pygame.draw.line(surf, c["band"], b_, e1, 3)
    # --- gözler ---
    d = r * 0.38
    ey = cy + r * 0.1
    ew = r * 0.22
    eh = r * 0.2
    iris = mix(c["color"], (0, 0, 0), 0.35)
    for sd in (-1, 1):
        ex = cx + sd * d
        closed = blink or (expr == "wink" and sd == 1)
        if closed:
            pygame.draw.line(surf, ol, ip((ex - ew, ey + 1)), ip((ex + ew, ey + 1)), 3)
            continue
        rect = (int(ex - ew), int(ey - eh), int(2 * ew), int(2 * eh))
        pygame.draw.ellipse(surf, (255, 255, 255), rect)
        pygame.draw.circle(surf, iris, (int(ex), int(ey + 1)), max(2, int(eh * 0.8)))
        pygame.draw.circle(surf, (10, 8, 14), (int(ex), int(ey + 1)), max(1, int(eh * 0.4)))
        pygame.draw.circle(surf, (255, 255, 255), (int(ex - 1), int(ey - 1)), 1)
        pygame.draw.ellipse(surf, ol, rect, 2)
        if expr == "cool":
            pygame.draw.rect(surf, skin, (int(ex - ew) - 1, int(ey - eh) - 2, int(2 * ew) + 2, int(eh) + 2))
            pygame.draw.line(surf, ol, ip((ex - ew - 1, ey)), ip((ex + ew + 1, ey)), 2)
    # --- kaşlar ---
    by = ey - r * 0.30
    bl = r * 0.2
    for sd in (-1, 1):
        ex = cx + sd * d
        inn = -sd
        ix, ox = ex + inn * bl, ex - inn * bl
        iy = oy = by
        if expr == "fierce":
            iy, oy = by + r * 0.1, by - r * 0.05
        elif expr == "angry":
            iy, oy = by + r * 0.16, by - r * 0.1
        elif expr == "smile":
            iy, oy = by - r * 0.02, by + r * 0.03
        elif expr == "grin":
            iy, oy = by - r * 0.06, by - r * 0.02
        elif expr == "cool":
            iy = oy = by + r * 0.05
        elif expr == "smirk":
            if sd == 1:
                iy, oy = by - r * 0.12, by - r * 0.08
            else:
                iy, oy = by + r * 0.08, by - r * 0.02
        elif expr == "wink":
            if sd == 1:
                iy, oy = by - r * 0.06, by - r * 0.04
            else:
                iy, oy = by + r * 0.04, by - r * 0.02
        pygame.draw.line(surf, bcol, ip((ix, iy)), ip((ox, oy)), 3)
    # --- ağız ---
    my = cy + r * 0.58
    mw = r * 0.3
    if extra != "mask":
        if expr == "fierce":
            pygame.draw.lines(surf, mc, False, [ip((cx - mw, my + 2)), ip((cx - mw * 0.3, my)),
                                                ip((cx + mw * 0.3, my)), ip((cx + mw, my + 2))], 3)
        elif expr == "angry":
            rect = (int(cx - mw * 0.8), int(my - r * 0.1), int(mw * 1.6), int(r * 0.34))
            pygame.draw.ellipse(surf, (90, 20, 30), rect)
            pygame.draw.rect(surf, (255, 255, 255), (int(cx - mw * 0.6), int(my - r * 0.07), int(mw * 1.2), int(r * 0.1)))
            pygame.draw.ellipse(surf, ol, rect, 2)
        elif expr == "calm":
            pygame.draw.line(surf, mc, ip((cx - mw * 0.6, my + 1)), ip((cx + mw * 0.6, my + 1)), 3)
        elif expr in ("smile", "wink"):
            pygame.draw.arc(surf, mc, (int(cx - mw), int(my - r * 0.3), int(2 * mw), int(r * 0.5)),
                            math.pi + 0.35, 2 * math.pi - 0.35, 3)
            if expr == "wink":
                pygame.draw.circle(surf, (235, 110, 130), (int(cx + mw * 0.4), int(my + r * 0.2)), max(2, int(r * 0.1)))
        elif expr == "smirk":
            pygame.draw.lines(surf, mc, False, [ip((cx - mw * 0.7, my + 2)), ip((cx + mw * 0.1, my + 3)),
                                                ip((cx + mw * 1.0, my - r * 0.08))], 3)
        elif expr == "grin":
            rect = (int(cx - mw * 1.1), int(my - r * 0.12), int(mw * 2.2), int(r * 0.42))
            pygame.draw.ellipse(surf, (90, 20, 30), rect)
            pygame.draw.rect(surf, (255, 255, 255), (int(cx - mw * 0.85), int(my - r * 0.08), int(mw * 1.7), int(r * 0.11)))
            pygame.draw.ellipse(surf, ol, rect, 2)
        elif expr == "cool":
            pygame.draw.line(surf, mc, ip((cx - mw * 0.5, my + 1)), ip((cx + mw * 0.4, my)), 3)
    # --- yüzün üstüne gelen ekstralar ---
    if extra == "scar":
        p1 = (cx - d - ew * 0.2, cy - r * 0.34)
        p2 = (cx - d + ew * 0.9, cy + r * 0.52)
        pygame.draw.line(surf, (175, 60, 60), ip(p1), ip(p2), 2)
        for k in (0.35, 0.65):
            px = p1[0] + (p2[0] - p1[0]) * k
            py = p1[1] + (p2[1] - p1[1]) * k
            pygame.draw.line(surf, (175, 60, 60), ip((px - 3, py - 1)), ip((px + 3, py + 1)), 2)
    if extra == "marks":
        for sd in (-1, 1):
            ex = cx + sd * d
            for k in range(2):
                x = ex - 3 + k * 6
                pygame.draw.line(surf, c["color"], ip((x, ey + eh + 3)),
                                 ip((x + 2 * sd, ey + eh + 3 + r * 0.3)), 2)
    if extra == "star":
        sx_, sy_, s_ = cx - d * 1.4, cy + r * 0.45, r * 0.17
        pts = [(sx_, sy_ - s_), (sx_ + s_ * 0.3, sy_ - s_ * 0.3), (sx_ + s_, sy_), (sx_ + s_ * 0.3, sy_ + s_ * 0.3),
               (sx_, sy_ + s_), (sx_ - s_ * 0.3, sy_ + s_ * 0.3), (sx_ - s_, sy_), (sx_ - s_ * 0.3, sy_ - s_ * 0.3)]
        pts = [ip(p) for p in pts]
        pygame.draw.polygon(surf, (255, 215, 60), pts)
        pygame.draw.polygon(surf, ol, pts, 1)


# ----------------------------------------------------------------------------
# HAVA OLAYLARI (kar / yağmur / rüzgâr)
# ----------------------------------------------------------------------------
WEATHER_OF = {0: "wind", 1: "snow", 2: "rain", 3: "wind"}
W_COL = {0: ((255, 255, 255), (255, 175, 195)),
         1: ((255, 255, 255), (225, 240, 255)),
         2: ((205, 215, 240), (130, 170, 110)),
         3: ((240, 215, 160), (225, 185, 110)),
         4: ((255, 170, 90), (255, 95, 40))}


class Weather(object):
    def __init__(self, kind, VW, tint=0):
        self.kind = kind
        self.VW = VW
        self.tint = tint % 5
        self.t = 0
        self.wdir = random.choice((-1, 1))
        self.wind = 0.0
        self.p = []
        self.sp = []
        self.flash = 0
        self.nextf = random.randint(240, 600)
        self.zig = None
        self.fl = None
        if kind == "rain":
            self.fl = pygame.Surface((VW, VH))
            self.fl.fill((235, 240, 255))
        n = {"snow": 80, "rain": 110, "wind": 28}.get(kind, 0)
        self.update_wind()
        for _ in range(n):
            self.p.append(self.spawn(True))

    def spawn(self, anywhere=False):
        VW = self.VW
        k = self.kind
        if k == "snow":
            gy = random.uniform(GROUND - 4, VH - 6)
            y = random.uniform(-10, gy) if anywhere else -8.0
            return [random.uniform(-20, VW + 20), y, random.uniform(0.9, 2.4),
                    random.choice((2, 2, 3, 4)), random.uniform(0, 6.28), gy]
        if k == "rain":
            gy = random.uniform(GROUND - 4, VH - 6)
            y = random.uniform(-20, gy) if anywhere else random.uniform(-40, -4)
            return [random.uniform(-20, VW + 20), y, random.uniform(15, 22), 0, 0, gy]
        x = random.uniform(-20, VW + 20) if anywhere else (-20.0 if self.wdir > 0 else VW + 20.0)
        return [x, random.uniform(40, VH - 20), random.uniform(0.8, 1.6),
                random.choice((2, 3, 3, 4)), random.uniform(0, 6.28), random.randint(0, 2)]

    def update_wind(self):
        k = self.kind
        s = math.sin(self.t * 0.012)
        if k == "wind":
            self.wind = self.wdir * (3.0 + 2.0 * s)
        elif k == "rain":
            self.wind = self.wdir * (1.2 + 0.5 * s)
        elif k == "snow":
            self.wind = self.wdir * (0.5 + 0.4 * s)
        else:
            self.wind = 0.0

    def update(self):
        k = self.kind
        if k == "clear":
            return
        self.t += 1
        self.update_wind()
        w = self.wind
        VW = self.VW
        if k == "snow":
            for q in self.p:
                q[4] += 0.05
                q[0] += w * 1.3 + math.sin(q[4]) * 0.6
                q[1] += q[2]
                if q[1] >= q[5]:
                    q[:] = self.spawn()
                elif q[0] < -30:
                    q[0] += VW + 60
                elif q[0] > VW + 30:
                    q[0] -= VW + 60
        elif k == "rain":
            for q in self.p:
                q[0] += w * 3.0
                q[1] += q[2]
                if q[1] >= q[5]:
                    if len(self.sp) < 40:
                        self.sp.append([q[0], q[5], 0])
                    q[:] = self.spawn()
                elif q[0] < -30:
                    q[0] += VW + 60
                elif q[0] > VW + 30:
                    q[0] -= VW + 60
            for s_ in self.sp:
                s_[2] += 1
            self.sp = [s_ for s_ in self.sp if s_[2] < 7]
            if self.flash > 0:
                self.flash -= 1
            if self.t >= self.nextf:
                self.flash = 10
                self.nextf = self.t + random.randint(360, 900)
                x = random.randint(80, VW - 80)
                y = 0
                pts = [(x, 0)]
                while y < GROUND - 60:
                    y += random.randint(24, 44)
                    x += random.randint(-24, 24)
                    pts.append((x, y))
                self.zig = pts
        else:
            for q in self.p:
                q[4] += 0.09
                q[0] += w * q[2]
                q[1] += math.sin(q[4]) * 0.7 + 0.15
                if (w > 0 and q[0] > VW + 30) or (w < 0 and q[0] < -30) or q[1] > VH:
                    q[:] = self.spawn()

    def draw(self, surf):
        k = self.kind
        if k == "snow":
            for q in self.p:
                pygame.draw.circle(surf, (255, 255, 255), (int(q[0]), int(q[1])), 1 + q[3] // 2)
        elif k == "rain":
            vx = self.wind * 3.0
            for q in self.p:
                pygame.draw.line(surf, (170, 190, 235), (int(q[0]), int(q[1])),
                                 (int(q[0] - vx * 0.9), int(q[1] - q[2] * 0.9)), 2 if q[2] > 19 else 1)
            for s_ in self.sp:
                wd = 3 + s_[2] * 2
                hh = 1 + s_[2] // 2
                pygame.draw.ellipse(surf, (190, 205, 240),
                                    (int(s_[0] - wd), int(s_[1] - hh), 2 * wd, 2 * hh), 1)
            if self.flash > 0 and self.fl is not None:
                if self.flash > 5 and self.zig:
                    pygame.draw.lines(surf, (255, 255, 255), False, [ip(p) for p in self.zig], 3)
                try:
                    self.fl.set_alpha(int(100 * self.flash / 10.0))
                    surf.blit(self.fl, (0, 0))
                except Exception:
                    pass
        elif k == "wind":
            streak, leaf = W_COL[self.tint]
            for q in self.p:
                x, y = int(q[0]), int(q[1])
                if q[5] == 0:
                    wd = max(2, int(q[3] * 2 * abs(math.cos(q[4]))))
                    pygame.draw.ellipse(surf, leaf, (x, y, wd, q[3] + 1))
                else:
                    L = abs(self.wind) * q[2] * 6
                    pygame.draw.line(surf, streak, (x, y), (int(x - self.wdir * L), y), 1)


def draw_star(surf, cx, cy, R, colr):
    pts = []
    for i in range(10):
        a = -math.pi / 2 + i * math.pi / 5
        rr = R if i % 2 == 0 else R * 0.45
        pts.append((int(cx + math.cos(a) * rr), int(cy + math.sin(a) * rr)))
    pygame.draw.polygon(surf, colr, pts)
    pygame.draw.polygon(surf, OUTLINE, pts, 2)


def draw_wins_counter(surf, m):
    # kazanılan maç sayacı (kampanya): üst ortada, zamanlayıcının altında
    cx = m.VW // 2
    lab = T("mwins")
    num = str(m.mwins)
    pw = text_w(lab, 16) + text_w(num, 28) + 52
    px0 = cx - pw // 2
    pygame.draw.rect(surf, OUTLINE, (px0 - 2, 92, pw + 4, 38))
    pygame.draw.rect(surf, (52, 36, 78), (px0, 94, pw, 34))
    pygame.draw.rect(surf, (230, 200, 80), (px0, 94, pw, 34), 2)
    draw_star(surf, px0 + 18, 111, 10, (255, 215, 60))
    text(surf, lab, 16, (235, 235, 245), px0 + 34, 111, "l")
    text(surf, num, 28, (255, 215, 60), px0 + pw - 10, 111, "r")


def draw_hud(surf, m):
    VW = m.VW
    bw = int(min(440, VW // 2 - 96))
    for i, f in enumerate((m.p1, m.p2)):
        left = (i == 0)
        x0 = 16 if left else VW - 16 - bw
        pygame.draw.rect(surf, (15, 10, 20), (x0 - 4, 12, bw + 8, 34))
        wt = int(bw * f.trail / float(f.maxhp))
        w = int(bw * f.hp / float(f.maxhp))
        ratio = f.hp / float(f.maxhp)
        colr = (80, 220, 90) if ratio > 0.5 else ((240, 200, 40) if ratio > 0.25 else (235, 60, 50))
        if left:
            pygame.draw.rect(surf, (235, 235, 235), (x0, 16, wt, 26))
            pygame.draw.rect(surf, colr, (x0, 16, w, 26))
        else:
            pygame.draw.rect(surf, (235, 235, 235), (x0 + bw - wt, 16, wt, 26))
            pygame.draw.rect(surf, colr, (x0 + bw - w, 16, w, 26))
        # mana
        mw = int(bw * 0.75)
        mx0 = x0 if left else x0 + bw - mw
        pygame.draw.rect(surf, (15, 10, 20), (mx0 - 2, 49, mw + 4, 14))
        mf = int(mw * f.mana / 100.0)
        ready = f.mana >= f.c["cost"]
        mcol = (255, 225, 70) if (ready and (m.frame // 8) % 2 == 0) else ((90, 170, 255) if not ready else (255, 170, 40))
        if left:
            pygame.draw.rect(surf, mcol, (mx0, 51, mf, 10))
        else:
            pygame.draw.rect(surf, mcol, (mx0 + mw - mf, 51, mf, 10))
        tick = int(mw * f.c["cost"] / 100.0)
        tx = mx0 + tick if left else mx0 + mw - tick
        pygame.draw.line(surf, (255, 255, 255), (tx, 49), (tx, 63), 2)
        # isim + galibiyetler
        ncol = (255, 120, 100) if f.c.get("boss") else (255, 255, 255)
        if left:
            text(surf, f.c["name"], 24, ncol, x0, 80, "l")
        else:
            text(surf, f.c["name"], 24, ncol, x0 + bw, 80, "r")
        for k in range(2):
            dx = (x0 + bw - 14 - k * 22) if left else (x0 + 14 + k * 22)
            on = m.wins[i] > k
            pygame.draw.circle(surf, (255, 215, 60) if on else (60, 50, 70), (dx, 80), 8)
            pygame.draw.circle(surf, (255, 255, 255), (dx, 80), 8, 2)
    # zamanlayıcı
    cx = VW // 2
    pygame.draw.rect(surf, (15, 10, 20), (cx - 36, 10, 72, 50))
    pygame.draw.rect(surf, (230, 200, 80), (cx - 36, 10, 72, 50), 3)
    secs = max(0, (m.timer + FPS - 1) // FPS)
    text(surf, str(secs), 38, (255, 255, 255), cx, 35)
    text(surf, T("round", m.round), 17, (230, 230, 240), cx, 76)
    draw_wins_counter(surf, m)
    if m.combo_t > 0 and m.combo_n >= 2:
        x = VW * 0.25 if m.combo_who == 0 else VW * 0.75
        text(surf, T("combo", m.combo_n), 36, (255, 220, 60), int(x), 130)


def make_match_cam(m):
    cam = Cam(m.VW)
    cam_follow(m, cam, True)
    m.cam = cam
    return cam


def cam_follow(m, cam, snap=False):
    """Dinamik kamera: dövüşçüleri takip eder, yakınlaşınca zoom yapar, hafif yörünge sallanır;
    raund başında süzülür, K.O.'da kazananın etrafında döner."""
    a, b = m.p1, m.p2
    VW = m.VW
    mid = (a.x + b.x) * 0.5
    dist = abs(a.x - b.x)
    ph = m.phase
    zt = clamp(1.30 - dist / 900.0, 1.0, 1.14)
    yt = clamp((mid - VW / 2.0) / (VW / 2.0), -1.0, 1.0) * 0.10
    pt = 0.10
    tx = mid
    if ph == "intro":
        pr = clamp(m.banner_t / float(max(1, m.banner_max)), 0.0, 1.0)     # 1 -> 0
        e = pr * pr
        yt += 0.50 * e
        pt = 0.10 + 0.14 * e
        zt = 1.0 + 0.06 * e
    elif ph in ("end", "done"):
        w = m.rwin
        k = clamp(m.pt / 80.0, 0.0, 1.0)
        if w is not None:
            tx = lerp(mid, w.x, 0.55 * k)
            zt = 1.0 + 0.16 * k
            yt += (0.34 if w.idx == 0 else -0.34) * k
            pt = 0.10 + 0.04 * k
    zt = min(zt, 430.0 / (dist * 0.5 + 40.0))
    zt = max(0.92, zt)
    if snap:
        cam.tx, cam.zoom, cam.yaw, cam.pitch = tx, zt, yt, pt
    else:
        cam.tx += (tx - cam.tx) * 0.12
        cam.zoom += (zt - cam.zoom) * 0.07
        cam.yaw += (yt - cam.yaw) * 0.07
        cam.pitch += (pt - cam.pitch) * 0.07
    cam.anchor = GROUND + (cam.zoom - 1.0) * 60.0
    cam.sync()


def draw_match(surf, m, stage, t=0):
    cam = getattr(m, "cam", None)
    if cam is None:
        cam = make_match_cam(m)
    else:
        cam_follow(m, cam)
    stage.draw(surf, cam, True, t, m.hype)
    for f in (m.p1, m.p2):
        draw_shadow(surf, cam, f.x, GROUND, f.c["scale"], clamp((GROUND - f.y) / 150.0, 0.0, 1.0))
    for f in sorted((m.p1, m.p2), key=lambda f_: -cam.dz(f_.x, 0.0)):
        draw_fighter(surf, f, cam, False)
    for pr in m.projs:
        draw_proj(surf, pr, m.frame, cam)
    for q in m.parts:
        pq = cam.proj(q[0], q[1], 0.0)
        r = max(1, int(q[6] * min(1.0, q[4] / 10.0) * pq[2]))
        pygame.draw.circle(surf, q[5], (int(pq[0]), int(pq[1])), r)
    for t in m.texts:
        pq = cam.proj(t[1], t[2], -40.0)
        text(surf, t[0], int(clamp(26 * pq[2], 18, 36)), t[4], int(pq[0]), int(pq[1]))
    m.weather.draw(surf)
    draw_hud(surf, m)
    if m.banner_t > 0:
        size = 92 if len(m.banner_text) <= 6 else 70
        text(surf, m.banner_text, size, m.banner_col, m.VW // 2, 215)
    if m.bolt_flash > 0 or m.cast_flash > 0:
        key = (m.VW, "w")
        if key not in _flash_img:
            s = pygame.Surface((m.VW, VH), pygame.SRCALPHA)
            s.fill((255, 255, 255, 90))
            _flash_img[key] = s
        if m.bolt_flash > 0:
            surf.blit(_flash_img[key], (0, 0))

# ----------------------------------------------------------------------------
# DOKUNMATİK GİRİŞ  (çoklu parmak + "iki tuşa aynı anda = büyü")
# ----------------------------------------------------------------------------
ATK_BTNS = ("LP", "HP", "LK", "HK")
DIR_BTNS = ("LEFT", "RIGHT", "UP", "DOWN")


class HumanInput(object):
    def __init__(self):
        self.fingers = {}      # parmak/tuş kimliği -> düğme adı
        self.q = []            # (kare, düğme) yeni basışlar
        self.recent = []
        self.spell_q = False

    def clear(self):
        self.fingers = {}
        self.q = []
        self.recent = []
        self.spell_q = False

    def down(self, fid, name, frame):
        self.fingers[fid] = name
        if name in ATK_BTNS:
            self.q.append((frame, name))
        elif name == "SPELL":
            self.spell_q = True
            self.fingers.pop(fid, None)

    def up(self, fid):
        self.fingers.pop(fid, None)

    def move(self, fid, name):
        if fid in self.fingers and name in DIR_BTNS and self.fingers[fid] in DIR_BTNS:
            self.fingers[fid] = name

    def poll(self, frame):
        held = set(self.fingers.values())
        inp = dict(move=(1 if "RIGHT" in held else 0) - (1 if "LEFT" in held else 0),
                   jump="UP" in held, down="DOWN" in held, attack=None, special=False)
        for pf, b in self.q:
            self.recent = [(fr, bb) for fr, bb in self.recent if pf - fr <= CHORD_WIN]
            if any(bb != b for fr, bb in self.recent):
                inp["special"] = True
                inp["attack"] = None
                self.recent = []
            else:
                self.recent.append((pf, b))
                inp["attack"] = b
        self.q = []
        if self.spell_q:
            inp["special"] = True
            inp["attack"] = None
            self.spell_q = False
        return inp


# ----------------------------------------------------------------------------
# ARAYÜZ YARDIMCILARI
# ----------------------------------------------------------------------------
def ui_button(surf, rect, label, size=30, color=(235, 190, 60)):
    x, y, w, h = rect
    pygame.draw.rect(surf, OUTLINE, (x - 3, y - 3, w + 6, h + 6))
    pygame.draw.rect(surf, mix(color, (0, 0, 0), 0.4), (x, y, w, h))
    pygame.draw.rect(surf, color, (x, y, w, h - 7))
    text(surf, label, size, (25, 15, 30), x + w // 2, y + (h - 7) // 2, shadow=False)


def make_buttons(VW, opa=0.4):
    spec = [
        ("LEFT", 74, 468, 52, (210, 210, 235)),
        ("DOWN", 196, 484, 46, (210, 210, 235)),
        ("RIGHT", 318, 468, 52, (210, 210, 235)),
        ("UP", 196, 378, 48, (190, 235, 200)),
        ("LP", VW - 258, 398, 46, (255, 160, 70)),
        ("HP", VW - 122, 388, 50, (255, 120, 50)),
        ("LK", VW - 258, 492, 46, (90, 180, 255)),
        ("HK", VW - 122, 490, 50, (60, 140, 255)),
        ("SPELL", VW // 2, 470, 40, (190, 110, 255)),
    ]
    base = int(255 * clamp(opa, 0.05, 1.0))
    out = []
    for name, cx, cy, r, colr in spec:
        b = dict(name=name, cx=cx, cy=cy, r=r)
        for key, pressed in (("off", False), ("on", True)):
            s = pygame.Surface((2 * r + 4, 2 * r + 4), pygame.SRCALPHA)
            fa = min(255, int(base * 0.45) + (110 if pressed else 0))
            ra = min(255, base + (100 if pressed else 0))
            ga = 255 if pressed else min(255, base + 50)
            c0 = (r + 2, r + 2)
            pygame.draw.circle(s, (colr[0], colr[1], colr[2], fa), c0, r)
            pygame.draw.circle(s, (255, 255, 255, ra), c0, r, 4)
            if name in DIR_BTNS:
                k = r * 0.45
                pts = {"LEFT": [(-k, 0), (k * 0.7, -k), (k * 0.7, k)],
                       "RIGHT": [(k, 0), (-k * 0.7, -k), (-k * 0.7, k)],
                       "UP": [(0, -k), (-k, k * 0.7), (k, k * 0.7)],
                       "DOWN": [(0, k), (-k, -k * 0.7), (k, -k * 0.7)]}[name]
                pygame.draw.polygon(s, (255, 255, 255, ga),
                                    [(int(c0[0] + p[0]), int(c0[1] + p[1])) for p in pts])
            else:
                tmp = pygame.Surface((2 * r + 4, 2 * r + 4), pygame.SRCALPHA)
                text(tmp, T("lbl_" + name), 28 if r >= 44 else 22, (255, 255, 255),
                     c0[0], c0[1], shadow=False)
                try:
                    tmp.set_alpha(ga)
                except Exception:
                    pass
                s.blit(tmp, (0, 0))
            b["img_" + key] = s
        out.append(b)
    return out


# ----------------------------------------------------------------------------
# OYUN (ekranlar + ana döngü)
# ----------------------------------------------------------------------------
LEVELS = ["KOLAY", "NORMAL", "ZOR"]


class Game(object):
    def __init__(self, screen):
        self.running = True
        self.fast_ok = True
        self.clock = pygame.time.Clock()
        self.gf = 0
        self.sel = 0
        self.level = 1
        self.mode = "menu"
        self.hi = HumanInput()
        self.finger_seen = False
        self.mouse_seen = False
        self.taps = []
        self.ui = []
        self.match = None
        self.order = []          # kampanya rakip sırası (karakter indeksleri; sonuncu = Boss)
        self.mwins = 0           # kampanyada kazanılan maç sayısı
        self.opp = 0
        self.theme = 0
        self.paused = False
        self.bgs = {}
        self.stages = {}
        self.won = False
        self.result_t = 0
        self.travel_t = 0
        self.world = None
        self.sw = self.sh = 0
        self.portrait = False
        self.VW = 960
        self.shake_off = (0, 0)
        cfg = load_cfg()
        set_lang(cfg.get("lang", "tr"))
        try:
            self.transp = clamp(float(cfg.get("transp", 0.6)), 0.0, 0.9)
        except Exception:
            self.transp = 0.6
        self.weather_on = bool(cfg.get("weather", True))
        try:
            self.q_mode = int(clamp(int(cfg.get("gfx", 0)), 0, 3))
        except Exception:
            self.q_mode = 0
        QUAL[0] = (2, 2, 1, 0)[self.q_mode]
        self.music = Music()
        self.music.on = bool(cfg.get("music", True))
        self.faces = {}
        self.drag = False
        self.q_ema = 16.7
        self.q_cool = 0
        self.mf = [Fighter(CHARS[i], 0, 1, 0) for i in range(len(CHARS))]
        self.set_size(screen.get_size())

    # --- boyut / yerleşim --------------------------------------------------
    def set_size(self, size):
        self.sw, self.sh = size
        self.portrait = self.sw < self.sh
        if self.portrait:
            return
        self.VW = int(clamp(round(VH * self.sw / float(self.sh)), 720, 1400))
        self.canvas = pygame.Surface((self.VW, VH))
        self.buttons = make_buttons(self.VW, 1.0 - self.transp)
        self.dim = pygame.Surface((self.VW, VH), pygame.SRCALPHA)
        self.dim.fill((0, 0, 0, 150))
        self.bgs = {}
        self.stages = {}
        self.world = None

    def save_all(self):
        save_cfg(dict(lang=LANG, transp=self.transp, weather=self.weather_on, gfx=self.q_mode,
                      music=self.music.on))

    def rebuild_buttons(self):
        if not self.portrait:
            self.buttons = make_buttons(self.VW, 1.0 - self.transp)

    def slider_geo(self):
        return (self.VW // 2 - 210, 262, 420, 34)

    def in_slider(self, x, y):
        sx, sy, sw, sh = self.slider_geo()
        return sx - 24 <= x <= sx + sw + 24 and sy - 24 <= y <= sy + sh + 24

    def set_slider(self, x):
        sx, sy, sw, sh = self.slider_geo()
        t = round(clamp((x - sx) / float(sw), 0.0, 1.0) * 0.9, 2)
        if abs(t - self.transp) >= 0.005:
            self.transp = t
            self.rebuild_buttons()

    def bg(self, theme):
        b = self.bgs.get(theme)
        if b is None:
            b = pygame.Surface((self.VW, VH))
            self.stage(theme).draw(b, Cam(self.VW), False)
            self.bgs[theme] = b
        return b

    def stage(self, theme):
        st = self.stages.get(theme)
        if st is None:
            st = Stage(self.VW, theme)
            self.stages[theme] = st
        return st

    def spell_btn_visible(self):
        return self.mouse_seen and not self.finger_seen

    def button_at(self, x, y):
        best = None
        bd = 1e9
        for b in self.buttons:
            if b["name"] == "SPELL" and not self.spell_btn_visible():
                continue
            d = math.hypot(x - b["cx"], y - b["cy"])
            if d <= b["r"] + 18 and d < bd:
                best = b["name"]
                bd = d
        return best

    # --- girişler ----------------------------------------------------------
    def pointer_down(self, fid, x, y):
        if self.mode == "fight" and not self.paused:
            if math.hypot(x - self.VW // 2, y - PAUSE_Y) < 34:
                self.paused = True
                self.hi.clear()
                sfx("ui")
                return
            name = self.button_at(x, y)
            if name:
                self.hi.down(fid, name, self.gf)
        else:
            if self.mode == "settings" and self.in_slider(x, y):
                self.drag = True
                self.set_slider(x)
            else:
                self.taps.append((x, y))

    def pointer_move(self, fid, x, y):
        if self.mode == "fight" and not self.paused:
            self.hi.move(fid, self.button_at(x, y))
        elif self.mode == "settings" and self.drag:
            self.set_slider(x)

    def pointer_up(self, fid):
        self.hi.up(fid)
        if self.drag:
            self.drag = False
            self.save_all()

    def on_key(self, key, down):
        back = getattr(pygame, "K_AC_BACK", None)
        if down and (key == pygame.K_ESCAPE or (back is not None and key == back)):
            if self.mode == "fight":
                self.paused = not self.paused
                self.hi.clear()
            elif self.mode == "menu":
                self.running = False
            else:
                self.mode = "menu"
            return
        km = {pygame.K_LEFT: "LEFT", pygame.K_RIGHT: "RIGHT", pygame.K_UP: "UP",
              pygame.K_DOWN: "DOWN", pygame.K_a: "LP", pygame.K_s: "HP",
              pygame.K_z: "LK", pygame.K_x: "HK", pygame.K_SPACE: "SPELL"}
        name = km.get(key)
        if name and self.mode == "fight" and not self.paused:
            if down:
                self.hi.down("k%d" % key, name, self.gf)
            else:
                self.hi.up("k%d" % key)

    def handle_events(self):
        FD = getattr(pygame, "FINGERDOWN", None)
        FM = getattr(pygame, "FINGERMOTION", None)
        FU = getattr(pygame, "FINGERUP", None)
        for e in pygame.event.get():
            t = e.type
            if t == pygame.QUIT:
                self.running = False
            elif t == getattr(pygame, "APP_WILLENTERBACKGROUND", -1):
                if self.mode == "fight":
                    self.paused = True
                self.hi.clear()
                if pygame.mixer.get_init():
                    pygame.mixer.pause()
                    pygame.mixer.music.pause()
            elif t == getattr(pygame, "APP_DIDENTERFOREGROUND", -1):
                if pygame.mixer.get_init():
                    pygame.mixer.unpause()
                    pygame.mixer.music.unpause()
            elif t == pygame.KEYDOWN:
                self.on_key(e.key, True)
            elif t == pygame.KEYUP:
                self.on_key(e.key, False)
            elif FD is not None and t in (FD, FM, FU):
                self.finger_seen = True
                fid = ("f", getattr(e, "finger_id", 0))
                x = e.x * self.VW
                y = e.y * VH
                if t == FD:
                    self.pointer_down(fid, x, y)
                elif t == FM:
                    self.pointer_move(fid, x, y)
                else:
                    self.pointer_up(fid)
            elif t in (pygame.MOUSEBUTTONDOWN, pygame.MOUSEBUTTONUP, pygame.MOUSEMOTION):
                if self.finger_seen or getattr(e, "touch", False):
                    continue
                self.mouse_seen = True
                x = e.pos[0] * self.VW / float(self.sw)
                y = e.pos[1] * VH / float(self.sh)
                if t == pygame.MOUSEBUTTONDOWN:
                    self.pointer_down("mouse", x, y)
                elif t == pygame.MOUSEBUTTONUP:
                    self.pointer_up("mouse")
                elif getattr(e, "buttons", (0,))[0]:
                    self.pointer_move("mouse", x, y)

    # --- mantık ------------------------------------------------------------
    def new_campaign(self):
        n = len(CHARS)
        # seçtiğin karakterden sonraki sırayla 9 rakip, en sonda Boss
        self.order = [(self.sel + k) % n for k in range(1, n)] + [BOSS_IDX]
        self.mwins = 0

    def opp_def(self):
        i = self.order[min(self.mwins, len(self.order) - 1)]
        return BOSS if i < 0 else CHARS[i]

    def start_match(self):
        if not self.order:
            self.new_campaign()
        idx = self.order[min(self.mwins, len(self.order) - 1)]
        opp = self.opp_def()
        boss = bool(opp.get("boss"))
        if boss:
            kind, tint = "wind", 4
            self.theme = BOSS_THEME
        else:
            tint = idx % NORMAL_THEMES
            kind = WEATHER_OF.get(tint, "clear")
            if random.random() < 0.25:
                kind = random.choice(("snow", "rain", "wind", "clear"))
            self.theme = idx
        if not self.weather_on:
            kind = "clear"
        self.opp = idx
        self.match = Match(self.VW, CHARS[self.sel], opp, self.level,
                           weather=kind, wtint=tint, boss=boss, mwins=self.mwins)
        self.paused = False
        self.hi.clear()
        self.mode = "fight"

    def do(self, act):
        sfx("ui")
        if act == "play":
            self.mode = "select"
        elif act == "how":
            self.mode = "howto"
        elif act == "settings":
            self.mode = "settings"
        elif act == "quit":
            self.running = False
        elif act in ("back", "menu"):
            self.mode = "menu"
            self.paused = False
            self.hi.clear()
        elif act == "toselect":
            self.mode = "select"
            self.paused = False
        elif isinstance(act, tuple) and act[0] == "card":
            self.sel = act[1]
        elif isinstance(act, tuple) and act[0] == "lang":
            set_lang(act[1])
            self.rebuild_buttons()
            self.save_all()
        elif act == "level":
            self.level = (self.level + 1) % 3
        elif act == "weather":
            self.weather_on = not self.weather_on
            self.save_all()
        elif act == "music":
            self.music.on = not self.music.on
            self.save_all()
        elif act == "gfx":
            self.q_mode = (self.q_mode + 1) % 4
            QUAL[0] = (2, 2, 1, 0)[self.q_mode]
            self.q_ema = 16.7
            self.q_cool = 240
            self.save_all()
        elif act == "start":
            self.new_campaign()
            self.start_match()
        elif act == "again":
            self.start_match()
        elif act == "resume":
            self.paused = False
            self.hi.clear()

    def on_tap(self, x, y):
        for rect, act in self.ui:
            if rect[0] <= x <= rect[0] + rect[2] and rect[1] <= y <= rect[1] + rect[3]:
                self.do(act)
                return

    def update(self):
        self.gf += 1
        taps, self.taps = self.taps, []
        for (x, y) in taps:
            self.on_tap(x, y)
        if self.mode == "fight" and not self.paused:
            m = self.match
            m.step(self.hi.poll(self.gf))
            if m.done:
                self.won = (m.winner == 0)
                if self.won:
                    self.mwins += 1
                    m.mwins = self.mwins
                self.mode = "result"
                self.result_t = 0
        elif self.mode == "result" and self.won and self.mwins < len(self.order):
            self.result_t += 1
            if self.result_t >= RESULT_WAIT:
                self.start_travel()
        elif self.mode == "travel":
            self.travel_t += 1
            if self.travel_t == TRAVEL_WAIT:
                sfx("spin")
            elif self.travel_t == TRAVEL_WAIT + TRAVEL_FLY:
                sfx("round")
            if self.travel_t >= TRAVEL_WAIT + TRAVEL_FLY + TRAVEL_LAND:
                self.start_match()
        for f in self.mf:
            f.anim += 1
        self.update_music()

    def update_music(self):
        key, vol = "menu", 0.5
        if self.mode in ("fight", "result", "travel") and self.order:
            key = self.opp_def()["id"]
            if self.mode == "result" and self.won and self.match:
                key = self.match.p2.c["id"]        # zafer ekranında aynı parça sürer
            if self.paused or self.mode == "result":
                vol = 0.2
        self.music.update(key, vol)

    def start_travel(self):
        self.travel_t = 0
        self.hi.clear()
        self.mode = "travel"

    # --- çizim -------------------------------------------------------------
    def draw_travel(self, s):
        VW = self.VW
        if self.world is None:
            self.world = build_world(VW)
        s.blit(self.world, (0, 0))
        opp = self.opp_def()
        boss = bool(opp.get("boss"))
        # yenilen ülkeler (yıldız) ve bekleyenler (nokta)
        for k, idx in enumerate(self.order):
            c = BOSS if idx < 0 else CHARS[idx]
            _, lon, lat = COUNTRY[c["id"]]
            x, y = ip(map_pt(VW, lon, lat))
            if k < self.mwins:
                draw_star(s, x, y, 11, (255, 215, 60))
            else:
                pygame.draw.circle(s, OUTLINE, (x, y), 7)
                pygame.draw.circle(s, c["color"], (x, y), 5)
        src = CHARS[self.order[self.mwins - 1]]
        a = map_pt(VW, *COUNTRY[src["id"]][1:])
        b = map_pt(VW, *COUNTRY[opp["id"]][1:])
        # yay şeklinde rota
        lift = min(130.0, 40.0 + math.hypot(b[0] - a[0], b[1] - a[1]) * 0.25)
        mx = (a[0] + b[0]) * 0.5
        my = max(70.0, (a[1] + b[1]) * 0.5 - lift)

        def route(t):
            u = 1.0 - t
            return (u * u * a[0] + 2 * u * t * mx + t * t * b[0],
                    u * u * a[1] + 2 * u * t * my + t * t * b[1])

        k = clamp((self.travel_t - TRAVEL_WAIT) / float(TRAVEL_FLY), 0.0, 1.0)
        k = k * k * (3 - 2 * k)
        for i in range(48):
            t = i / 48.0
            colr = (255, 225, 90) if t <= k else (140, 170, 215)
            pygame.draw.circle(s, colr, ip(route(t)), 3 if t <= k else 2)
        # hedefte yanıp sönen halka
        r = 12 + (self.travel_t % 30) // 2
        pygame.draw.circle(s, (255, 80, 60), ip(b), r, 3)
        x, y = route(k)
        x0, y0 = route(max(0.0, k - 0.02))
        x1, y1 = route(min(1.0, k + 0.02))
        draw_plane(s, x, y, x1 - x0, y1 - y0, 1.0 + 0.45 * math.sin(math.pi * k))
        # başlık
        pygame.draw.rect(s, (12, 10, 28), (0, 0, VW, 52))
        text(s, T("tour"), 32, (255, 205, 50), 20, 26, "l")
        cname = tr3(COUNTRY[opp["id"]][0])
        text(s, "%s  >  %s" % (tr3(COUNTRY[src["id"]][0]), cname), 24,
             (255, 255, 255), VW - 20, 26, "r")
        if self.travel_t < TRAVEL_WAIT + TRAVEL_FLY:
            if boss:
                text(s, T("nextboss"), 26, (255, 110, 90), VW // 2, VH - 24)
            else:
                text(s, T("nextinfo", opp["name"], self.mwins + 1, len(self.order)), 24,
                     (220, 235, 255), VW // 2, VH - 24)
        else:                       # varış: rakip kartı
            s.blit(self.dim, (0, 0))
            cx = VW // 2
            pygame.draw.rect(s, OUTLINE, (cx - 174, 106, 348, 328))
            pygame.draw.rect(s, mix(opp["color"], (0, 0, 0), 0.7), (cx - 170, 110, 340, 320))
            pygame.draw.rect(s, opp["color"], (cx - 170, 110, 340, 320), 4)
            text(s, cname, 40, (255, 215, 60), cx, 144)
            if boss:
                f = Fighter(BOSS, cx, -1, 1)
                f.y = f.gy = 366.0
                tcam = Cam(VW, 366)
                draw_fighter(s, f, tcam)
            else:
                draw_face(s, cx, 260, 70, opp)
            text(s, opp["name"], 40, opp["color"], cx, 392)

    def reg(self, rect, act):
        self.ui.append((rect, act))

    def draw_title_scene(self, surf, theme=0):
        self.stage(theme).draw(surf, Cam(self.VW), False, self.gf)

    def draw_menu(self, s):
        VW = self.VW
        self.draw_title_scene(s, 0)
        for i, (idx, x, face) in enumerate(((0, VW * 0.17, 1), (2, VW * 0.83, -1))):
            f = self.mf[idx]
            f.x, f.y, f.gy, f.facing, f.state = x, GROUND + 20, GROUND + 20, face, "idle"
            draw_fighter(s, f)
        text(s, T("t1"), 118, (255, 205, 50), VW // 2, 108)
        text(s, T("t2"), 70, (255, 255, 255), VW // 2, 196)
        bw = 330
        for y, h, act, lbl, sz, colr in (
                (252, 56, "play", T("play"), 38, (235, 190, 60)),
                (316, 48, "how", T("how"), 26, (120, 200, 255)),
                (376, 48, "settings", T("settings"), 26, (190, 150, 255)),
                (436, 44, "quit", T("quit"), 22, (230, 110, 110))):
            r = (VW // 2 - bw // 2, y, bw, h)
            self.reg(r, act)
            ui_button(s, r, lbl, sz, colr)

    def draw_howto(self, s):
        VW = self.VW
        self.draw_title_scene(s, 2)
        s.blit(self.dim, (0, 0))
        text(s, T("how"), 48, (255, 205, 50), VW // 2, 46)
        cols = ((255, 255, 255), (255, 255, 255), (255, 190, 120), (130, 200, 255),
                (255, 230, 90), (255, 255, 255), (255, 255, 255), (255, 255, 255),
                (255, 255, 255), (255, 120, 100))
        for i in range(10):
            text(s, T("how%d" % i), 22, cols[i], VW // 2, 98 + i * 37)
        self.reg((VW // 2 - 110, 478, 220, 44), "back")
        ui_button(s, (VW // 2 - 110, 478, 220, 44), T("ok"), 24)

    def draw_settings(self, s):
        VW = self.VW
        self.draw_title_scene(s, 3)
        s.blit(self.dim, (0, 0))
        text(s, T("settings"), 48, (255, 205, 50), VW // 2, 46)
        text(s, T("language"), 28, (255, 255, 255), VW // 2, 98)
        names = (("tr", "TÜRKÇE"), ("en", "ENGLISH"), ("ru", "РУССКИЙ" if CY_OK else "RUSSIAN"))
        bw, gap = 250, 16
        x0 = (VW - (3 * bw + 2 * gap)) // 2
        for i, (code, nm) in enumerate(names):
            r = (x0 + i * (bw + gap), 122, bw, 60)
            self.reg(r, ("lang", code))
            ui_button(s, r, nm, 30, (120, 255, 140) if LANG == code else (150, 150, 170))
        text(s, "%s: %d%%" % (T("transp"), int(round(self.transp * 100))), 28,
             (255, 255, 255), VW // 2, 226)
        sx, sy, sw, sh = self.slider_geo()
        pygame.draw.rect(s, OUTLINE, (sx - 4, sy + 6, sw + 8, 22))
        pygame.draw.rect(s, (50, 44, 70), (sx, sy + 10, sw, 14))
        fw = int(sw * self.transp / 0.9)
        pygame.draw.rect(s, (120, 200, 255), (sx, sy + 10, fw, 14))
        pygame.draw.circle(s, OUTLINE, (sx + fw, sy + 17), 20)
        pygame.draw.circle(s, (255, 215, 60), (sx + fw, sy + 17), 16)
        for k, (act, lbl, colr) in enumerate((
                ("weather", T("weather") + ": " + (T("on") if self.weather_on else T("off")),
                 (120, 255, 140) if self.weather_on else (150, 150, 170)),
                ("gfx", T("gfx") + ": " + T("g%d" % self.q_mode), (120, 200, 255)),
                ("music", T("music") + ": " + (T("on") if self.music.on else T("off")),
                 (120, 255, 140) if self.music.on else (150, 150, 170)))):
            r = (VW // 2 - 354 + k * 238, 308, 232, 38)
            self.reg(r, act)
            ui_button(s, r, lbl, 17, colr)
        for k, nm in enumerate(("LEFT", "HP", "SPELL")):
            for b in self.buttons:
                if b["name"] == nm:
                    px = VW // 2 + (k - 1) * 170
                    img = b["img_on"] if k == 1 else b["img_off"]
                    s.blit(img, (px - b["r"] - 2, 404 - b["r"] - 2))
        self.reg((VW // 2 - 110, 468, 220, 50), "back")
        ui_button(s, (VW // 2 - 110, 468, 220, 50), T("back"), 26)

    def draw_select(self, s):
        VW = self.VW
        self.draw_title_scene(s, 1)
        s.blit(self.dim, (0, 0))
        text(s, T("select"), 42, (255, 205, 50), VW // 2, 38)
        cw, ch, gap = 98, 100, 8
        gx, top = 24, 70
        for i, c in enumerate(CHARS):
            x = gx + (i % 5) * (cw + gap)
            y = top + (i // 5) * (ch + gap)
            sel = (i == self.sel)
            pygame.draw.rect(s, (255, 215, 60) if sel else (20, 15, 30), (x - 3, y - 3, cw + 6, ch + 6))
            pygame.draw.rect(s, mix(c["color"], (0, 0, 0), 0.6) if sel else (45, 38, 62), (x, y, cw, ch))
            cx = x + cw // 2
            blink = ((self.gf + i * 17) % 160) < 7
            key = (i, blink)
            img = self.faces.get(key)
            if img is None:
                img = pygame.Surface((cw, 82), pygame.SRCALPHA)
                draw_face(img, cw // 2, 42, 27, c, blink)
                self.faces[key] = img
            s.blit(img, (x, y))
            text(s, c["name"], 19, (255, 255, 255), cx, y + ch - 13)
            self.reg((x, y, cw, ch), ("card", i))
        c = CHARS[self.sel]
        px = (gx + 5 * (cw + gap) + VW) // 2
        f = self.mf[self.sel]
        f.x, f.y, f.gy, f.facing, f.state = px, 332, 332, -1, "idle"
        tcam = Cam(VW, 332)             # seçilen karakter 3B olarak yavaşça döner
        tcam.tx = px
        tcam.X0 = px
        tcam.yaw = math.sin(self.gf * 0.021) * 0.8
        tcam.pitch = 0.13
        tcam.sync()
        draw_fighter(s, f, tcam)
        text(s, c["name"], 34, c["color"], px, 90)
        text(s, tr3(c["title"]), 20, (255, 255, 255), px, 120)
        text(s, T("spell", tr3(c["spell_name"]), c["cost"]), 28, c["color"], VW // 2, 372)
        text(s, tr3(c.get("desc") or SPELL_DESC[c["spell"]]), 22, (255, 255, 255), VW // 2, 404)
        text(s, T("stats", c["hp"], int(c["speed"] * 10)), 20, (200, 200, 220), VW // 2, 432)
        by = 462
        self.reg((24, by, 150, 56), "back")
        ui_button(s, (24, by, 150, 56), T("back"), 26, (230, 110, 110))
        lw = 300
        self.reg((VW // 2 - lw - 10, by, lw, 56), "level")
        ui_button(s, (VW // 2 - lw - 10, by, lw, 56),
                  T("diff") + LEVELS_T[li()][self.level], 26, (120, 200, 255))
        self.reg((VW // 2 + 10, by, lw, 56), "start")
        ui_button(s, (VW // 2 + 10, by, lw, 56), T("start"), 34)

    def draw_controls(self, s):
        held = set(self.hi.fingers.values())
        for b in self.buttons:
            if b["name"] == "SPELL" and not self.spell_btn_visible():
                continue
            img = b["img_on"] if b["name"] in held else b["img_off"]
            s.blit(img, (b["cx"] - b["r"] - 2, b["cy"] - b["r"] - 2))
        px, py = self.VW // 2, PAUSE_Y
        pygame.draw.circle(s, (20, 15, 30), (px, py), 22)
        pygame.draw.circle(s, (255, 255, 255), (px, py), 22, 2)
        pygame.draw.rect(s, (255, 255, 255), (px - 8, py - 9, 5, 18))
        pygame.draw.rect(s, (255, 255, 255), (px + 3, py - 9, 5, 18))

    def draw_fight(self, s):
        draw_match(s, self.match, self.stage(self.theme), self.gf)
        self.draw_controls(s)
        if self.paused:
            s.blit(self.dim, (0, 0))
            text(s, T("paused"), 60, (255, 255, 255), self.VW // 2, 150)
            self.reg((self.VW // 2 - 150, 220, 300, 60), "resume")
            ui_button(s, (self.VW // 2 - 150, 220, 300, 60), T("resume"), 32)
            self.reg((self.VW // 2 - 150, 300, 300, 56), "menu")
            ui_button(s, (self.VW // 2 - 150, 300, 300, 56), T("menu"), 28, (230, 110, 110))

    def draw_result(self, s):
        draw_match(s, self.match, self.stage(self.theme), self.gf)
        s.blit(self.dim, (0, 0))
        draw_wins_counter(s, self.match)    # karartmanın üstünde, her zaman okunur
        VW = self.VW
        total = len(self.order)
        final = self.won and self.mwins >= total
        white = (255, 255, 255)
        if final:
            for i in range(70):
                x = (i * 97 + int(math.sin(i * 1.7 + self.gf * 0.03) * 24)) % VW
                y = (i * 53 + self.gf * (2 + i % 3)) % VH
                pygame.draw.rect(s, CONFETTI[i % len(CONFETTI)], (x, y, 7, 11))
            text(s, T("champ"), 80, (255, 215, 60), VW // 2, 178)
            text(s, T("champmsg"), 26, white, VW // 2, 232)
            text(s, T("winmsg", CHARS[self.sel]["name"]), 24, (255, 230, 150), VW // 2, 262)
            rows = ((T("toselect"), "toselect", (120, 200, 255)),
                    (T("menu"), "menu", (230, 110, 110)))
        elif self.won:              # düğme yok: birazdan harita kendiliğinden açılır
            text(s, T("won"), 80, (255, 215, 60), VW // 2, 178)
            text(s, T("winmsg", CHARS[self.sel]["name"]), 26, white, VW // 2, 232)
            rows = ()
        else:
            text(s, T("lost"), 80, (235, 70, 60), VW // 2, 178)
            text(s, T("retry"), 28, white, VW // 2, 232)
            rows = ((T("again"), "again", (235, 190, 60)),
                    (T("toselect"), "toselect", (120, 200, 255)),
                    (T("menu"), "menu", (230, 110, 110)))
        bw = 320
        for i, (lbl, act, colr) in enumerate(rows):
            r = (VW // 2 - bw // 2, 292 + i * 64, bw, 54)
            self.reg(r, act)
            ui_button(s, r, lbl, 28, colr)

    def draw(self):
        self.ui = []
        s = self.canvas
        m = self.mode
        if m == "menu":
            self.draw_menu(s)
        elif m == "howto":
            self.draw_howto(s)
        elif m == "select":
            self.draw_select(s)
        elif m == "settings":
            self.draw_settings(s)
        elif m == "fight":
            self.draw_fight(s)
        elif m == "result":
            self.draw_result(s)
        elif m == "travel":
            self.draw_travel(s)
        shake = self.match.shake if (m == "fight" and self.match) else 0.0
        self.present(shake)

    def present(self, shake=0.0):
        screen = pygame.display.get_surface()
        sw, sh = self.sw, self.sh
        try:
            if shake > 0.8:
                screen.fill((0, 0, 0))
                img = pygame.transform.scale(self.canvas, (sw, sh))
                k = shake * sw / float(self.VW)
                screen.blit(img, (int(random.uniform(-k, k)), int(random.uniform(-k, k))))
            elif self.fast_ok:
                try:
                    pygame.transform.scale(self.canvas, (sw, sh), screen)
                except Exception:
                    self.fast_ok = False
                    screen.blit(pygame.transform.scale(self.canvas, (sw, sh)), (0, 0))
            else:
                screen.blit(pygame.transform.scale(self.canvas, (sw, sh)), (0, 0))
        except Exception:
            pass
        pygame.display.flip()

    def draw_rotate(self):
        screen = pygame.display.get_surface()
        screen.fill((12, 10, 24))
        w, h = screen.get_size()
        text(screen, T("rot1"), max(24, w // 14), (255, 220, 80), w // 2, h // 2 - 20)
        text(screen, T("rot2"), max(16, w // 28),
             (220, 220, 230), w // 2, h // 2 + 30)
        pygame.display.flip()

    def run(self):
        # Zaman bazlı adım: telefon yavaş çizse bile oyun hızı sabit kalır
        acc = 0.0
        step_ms = 1000.0 / FPS
        while self.running:
            ms = self.clock.tick(FPS)
            self.q_ema = self.q_ema * 0.94 + ms * 0.06
            if self.q_cool > 0:
                self.q_cool -= 1
            elif self.q_mode == 0 and self.mode in ("fight", "result") and self.q_ema > 25.0 and QUAL[0] > 0:
                QUAL[0] -= 1                # telefon yavaşsa 3B detayı otomatik azalır
                self.q_ema = 16.7
                self.q_cool = 240
            acc = min(acc + ms, step_ms * 3.5)
            cur = pygame.display.get_surface().get_size()
            if cur != (self.sw, self.sh):
                self.set_size(cur)
            self.handle_events()
            if self.portrait:
                self.draw_rotate()
                acc = 0.0
            else:
                n = int(acc // step_ms)
                if n < 1 and self.gf == 0:
                    n = 1
                for _ in range(n):
                    self.update()
                acc -= n * step_ms
                self.draw()
        pygame.quit()


def main():
    try:
        pygame.mixer.pre_init(22050, -16, 1, 512)
    except Exception:
        pass
    pygame.init()
    try:
        screen = pygame.display.set_mode((0, 0), pygame.FULLSCREEN)
    except Exception:
        screen = pygame.display.set_mode((1280, 720))
    pygame.display.set_caption("Sokak Dövüşçüleri")
    init_fonts()
    init_sound()
    Game(screen).run()


if __name__ == "__main__":
    main()
