"""Render the 26-state beeper's first 1,000 transitions as a PNG (requires Pillow)."""

import argparse
from dataclasses import dataclass
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


# Columns are read-0 and read-1. Each instruction gives write, move, next state.
TABLE = {
    "A": ("0LK", "1RH"), "N": ("0LJ", "1LN"),
    "B": ("1LB", "1LD"), "O": ("0RT", "0RE"),
    "C": ("1LC", "1LI"), "P": ("1LL", "0RP"),
    "D": ("1LD", "0LN"), "Q": ("0RC", "1LU"),
    "E": ("1RA", "1RE"), "R": ("1RG", "1RH"),
    "F": ("1RL", "1RP"), "S": ("0RK", "1RS"),
    "G": ("0RG", "0RQ"), "T": ("0RT", "0RO"),
    "H": ("0RH", "1RQ"), "U": ("0LU", "0LR"),
    "I": ("0LW", "0LE"), "V": ("0RT", "0LV"),
    "J": ("1RS", "1LJ"), "W": ("0LB", "0LM"),
    "K": ("1LF", "1RK"), "X": ("0RZ", "1RY"),
    "L": ("0LD", "0RX"), "Y": ("1LI", "1LG"),
    "M": ("0LM", "0LV"), "Z": ("1LK", "0LF"),
}

STEPS = 1000
CELL = 12
DEFAULT_OUTPUT = Path(__file__).resolve().parents[1] / "docs" / "first_1000_steps.png"


@dataclass(frozen=True)
class Frame:
    state: str
    head: int
    ones: frozenset[int]

    def beeps(self):
        return self.state == "C" and self.head not in self.ones

    def checkpoint(self):
        """Return the README notation when the head and tape match a checkpoint."""
        if self.state not in ("T", "F") or not self.ones:
            return None
        cells = sorted(self.ones)
        runs = [1]
        for prev, pos in zip(cells, cells[1:]):
            if pos == prev + 1:
                runs[-1] += 1
            elif pos == prev + 2:
                runs.append(1)
            else:
                return None  # Checkpoint runs have exactly one zero between them.
        if self.state == "T" and self.head == cells[0]:
            return "T(" + ",".join(map(str, runs)) + ")"
        if self.state == "F" and len(runs) >= 2 and self.head == cells[0] + runs[0]:
            return f"F({runs[0]};" + ",".join(map(str, runs[1:])) + ")"
        return None


def simulate(steps):
    """Yield the blank initial configuration, then one configuration after each step."""
    state, head = "A", 0
    ones = set()
    yield Frame(state, head, frozenset(ones))
    for _ in range(steps):
        write, move, state = TABLE[state][head in ones]
        if write == "1":
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if move == "R" else -1
        yield Frame(state, head, frozenset(ones))


def render(frames):
    # Every written cell was visited by the head. Keep the columns fixed in time.
    first = min(f.head for f in frames) - 1
    last = max(f.head for f in frames) + 1
    left, top = 68, 68
    right = left + CELL * (last - first + 1)
    bottom = top + CELL * len(frames)
    paper, zero, one = "#f1f4f6", "#ffffff", "#26394b"
    head_on_zero, head_on_one = "#00665f", "#a0f5e7"
    highlights = {
        "C": ("#ac2238", "#ffe2db"),
        "T": ("#16723a", "#dff5df"),
        "F": ("#195ba1", "#dfedff"),
    }
    ink, muted = "#172a3a", "#526576"
    checkpoints = {i: f"{i}: {label}" for i, frame in enumerate(frames)
                   if (label := frame.checkpoint()) is not None}
    heading = "Elapsed / checkpoint"
    font = ImageFont.load_default()
    label_width = max(font.getbbox(text)[2] for text in [heading, *checkpoints.values()])
    image = Image.new("RGB", (right + 8 + label_width + 8, bottom + 8), paper)
    draw = ImageDraw.Draw(image)
    try:
        state_font = ImageFont.truetype("DejaVuSansMono-Bold.ttf", CELL)
    except OSError:
        state_font = ImageFont.load_default()

    def cell_x(position):
        return left + CELL * (position - first)

    def draw_state(x, y, state, color):
        xmin, ymin, xmax, ymax = state_font.getbbox(state)
        origin = (x + (CELL - xmin - xmax) // 2, y + (CELL - ymin - ymax) // 2)
        draw.text(origin, state, font=state_font, fill=color)

    draw.text((8, 5), f"26-state beeper  /  {len(frames) - 1:,} steps", fill=ink)
    for x, color, label in [(8, zero, "0"), (48, one, "1")]:
        draw.rectangle((x, 24, x+7, 31), fill=color, outline=muted if label == "0" else color)
        draw.text((x+12, 22), label, fill=ink)
    draw_state(88, 21, "A", head_on_zero)
    draw.text((104, 22), "state at head", fill=ink)
    for x, state, label in [(206, "C", "beep (C reads 0)"), (340, "T", "T-checkpoint"),
                            (454, "F", "F-checkpoint")]:
        draw_state(x, 21, state, highlights[state][0])
        draw.text((x+16, 22), label, fill=ink)
    draw.text((8, 39), "Rows precede the numbered step. Checkpoints give completed steps.", fill=muted)
    draw.text((8, top-14), "Step", fill=ink)
    draw.text((right+8, top-14), heading, fill=ink, font=font)
    for pos in range(first, last+1):
        if pos % 5 == 0:
            x = cell_x(pos) + CELL // 2
            label = str(pos)
            draw.text((x-draw.textlength(label)/2, top-16), label, fill=muted)
            draw.line((x, top-4, x, top-1), fill=muted)

    draw.rectangle((left, top, right-1, bottom-1), fill=zero)
    for i, frame in enumerate(frames):
        y = top + CELL * i
        final = i == len(frames)-1
        beeping = not final and frame.beeps()
        checkpoint = checkpoints.get(i)
        letter_color = head_on_one if frame.head in frame.ones else head_on_zero
        if beeping or checkpoint:
            accent, tint = highlights[frame.state]
            draw.rectangle((left, y, right-1, y+CELL-1), fill=tint)
            draw.line((left, y, right-1, y), fill=accent)
            letter_color = tint if frame.head in frame.ones else accent
        for pos in frame.ones:
            x = cell_x(pos)
            draw.rectangle((x, y, x+CELL-1, y+CELL-1), fill=one)
        draw_state(cell_x(frame.head), y, frame.state, letter_color)

        step = i + 1
        tick_y = y + CELL // 2
        if checkpoint:
            draw.text((right+8, tick_y-5), checkpoint, fill=accent, font=font)
        if beeping:
            draw.text((4, tick_y-5), f"{step} BEEP", fill=accent)
            draw.line((54, tick_y, left-1, tick_y), fill=accent)
        elif not final and (step == 1 or step % 100 == 0):
            draw.text((8, tick_y-5), str(step), fill=muted)
            draw.line((left-6, tick_y, left-1, tick_y), fill=muted)
    return image


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, default=DEFAULT_OUTPUT,
                        help="output PNG (default: wa0_beeper/docs/first_1000_steps.png)")
    args = parser.parse_args()
    frames = list(simulate(STEPS))
    image = render(frames)
    image.save(args.output, format="PNG")
    beeps = [str(i) for i, frame in enumerate(frames[:-1], start=1) if frame.beeps()]
    print(f"{args.output} ({image.width} x {image.height} px); beeping steps: {', '.join(beeps)}")


if __name__ == "__main__":
    main()
