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
print("ok pillow")
