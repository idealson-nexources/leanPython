import io

from PIL import Image, ImageChops, ImageDraw, ImageFilter, features

im = Image.new("RGB", (64, 48), (255, 0, 0))
draw = ImageDraw.Draw(im)
draw.rectangle((0, 0, 31, 47), fill=(0, 0, 255))
draw.ellipse((40, 10, 60, 30), outline="white")
small = im.resize((32, 24), Image.Resampling.LANCZOS)
assert small.size == (32, 24) and small.getpixel((3, 3)) == (0, 0, 255)


def through(image, format, **options):
    f = io.BytesIO()
    image.save(f, format, **options)
    f.seek(0)
    out = Image.open(f)
    assert out.format == format
    out.load()
    return out


assert ImageChops.difference(through(im, "PNG"), im).getbbox() is None
j = through(im, "JPEG", quality=90)
assert j.size == im.size and all(abs(a - b) < 12 for a, b in zip(j.getpixel((5, 5)), (0, 0, 255)))
assert through(im.convert("P"), "GIF").convert("RGB").getpixel((5, 5)) == (0, 0, 255)
assert im.convert("L").getpixel((63, 47)) == 76
assert im.rotate(90, expand=True).size == (48, 64)
assert im.crop((30, 0, 34, 1)).tobytes() == b"\0\0\xff" * 2 + b"\xff\0\0" * 2
im.filter(ImageFilter.GaussianBlur(2))
assert Image.frombytes("L", (2, 2), b"abcd").tobytes() == b"abcd"
assert im.histogram()[255] == 64 * 48 - 32 * 48 or im.histogram()[255] > 1000
assert im.split()[2].getextrema() == (0, 255)
thumb = im.copy()
thumb.thumbnail((16, 16))
assert thumb.size == (16, 12)
assert features.check("jpg") and features.check("zlib")
try:
    Image.open(io.BytesIO(b"not an image"))
except Image.UnidentifiedImageError:
    pass
else:
    raise AssertionError

# values that are compared with those of CPython
import hashlib


def sha(image):
    return image.mode, image.size, hashlib.sha256(image.tobytes()).hexdigest()[:16]


grad = Image.linear_gradient("L").resize((40, 30))
noise = Image.frombytes("RGB", (40, 30), bytes((i * 7919 >> 3) & 255 for i in range(3600)))
for name, f in {
    "resize": lambda: noise.resize((17, 23), Image.Resampling.BICUBIC), "rotate": lambda: noise.rotate(33, Image.Resampling.BILINEAR),
    "blur": lambda: noise.filter(ImageFilter.GaussianBlur(1.5)), "median": lambda: noise.filter(ImageFilter.MedianFilter(3)),
    "kernel": lambda: noise.filter(ImageFilter.Kernel((3, 3), [1, 2, 1, 0, 0, 0, -1, -2, -1], 4, 10)), "L": lambda: noise.convert("L"),
    "HSV": lambda: noise.convert("HSV"), "CMYK": lambda: noise.convert("CMYK"), "F": lambda: grad.convert("F"), "I;16": lambda: grad.convert("I;16"),
    "1": lambda: grad.convert("1"), "quantize": lambda: noise.quantize(8), "point": lambda: noise.point(lambda v: v * 0.5 + 3),
    "blend": lambda: Image.blend(noise, noise.transpose(Image.Transpose.ROTATE_180), 0.3), "merge": lambda: Image.merge("RGB", [grad] * 3),
    "affine": lambda: noise.transform((30, 30), Image.Transform.AFFINE, (1.1, 0.2, -3, 0.1, 0.9, 2.5), Image.Resampling.BICUBIC),
    "composite": lambda: Image.composite(noise, im.resize((40, 30)), grad), "draw": lambda: im,
}.items():
    print(name, *sha(f()))
print(noise.getpixel((3, 4)), grad.convert("F").getpixel((3, 4)), noise.getextrema(), noise.convert("P").getcolors()[:3], noise.getbbox())
print([round(v, 6) for v in __import__("PIL.ImageStat").ImageStat.Stat(noise).mean], round(noise.entropy(), 6))
exif = Image.Exif()
exif[0x010F], exif[0x011A] = "maker", 72.5
t = through(noise, "TIFF", compression="tiff_lzw", dpi=(72, 90.5), exif=exif)
print(sha(t), t.info["dpi"], t.getexif()[0x010F], float(t.getexif()[0x011A]), t.tag_v2[256])
for form in "BMP PPM TGA PCX WEBP".split():
    print(form, *sha(through(noise, form, **({"lossless": True} if form == "WEBP" else {}))))
a = through(im, "GIF", save_all=True, append_images=[noise.resize(im.size)], duration=[40, 70], loop=2)
print(a.n_frames, a.info["duration"], a.info["loop"])
print(ImageDraw.Draw(im).textbbox((1, 2), "Hello", font=__import__("PIL.ImageFont").ImageFont.load_default_imagefont()))
print("ok pillow")
