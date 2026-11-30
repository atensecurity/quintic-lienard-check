import sys
from PIL import Image
for f in sys.argv[1:]:
    im = Image.open(f).convert("RGBA")
    bg = Image.new("RGBA", im.size, (255, 255, 255, 255)); bg.alpha_composite(im)
    w, h = bg.size
    bg = bg.convert("RGB")
    bg.crop((int(w*0.08), int(h*0.05), int(w*0.92), int(h*0.52))).save(f.replace(".png", "_a.png"))
    bg.crop((int(w*0.08), int(h*0.48), int(w*0.92), int(h*0.95))).save(f.replace(".png", "_b.png"))
