<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
  <img alt="demos" src="assets/mark.svg" width="112">
</picture>

# demos

four reversible interactive instruments built on softspace, consolidated in one repository and served edge to edge on aquariuslab.org subdomains.

## instruments

- [`water`](https://water.aquariuslab.org/): drag the glass to lift or tilt it. scroll to rewind (`water/`, from `fb0fdc1`).
- [`beach`](https://beach.aquariuslab.org/): touch the surf. press `R` to reverse time (`beach/`, from `d233a2e`).
- [`brot`](https://brot.aquariuslab.org/): pinch to zoom. press `R` to retrace the path (`brot/`, from `1fde0f7`).
- [`fluid`](https://fluid.aquariuslab.org/): drag the stone through the waterfall. tap the clock to reverse the running flow (`fluid/`, from `4736470`).

the [aquarius lab edition](https://git.colony.technology/aquariuslab/demos) also includes [smoke](https://smoke.aquariuslab.org/). hold to pull and let go to puff, then turn the clock back to the match. the smoke lives in [qbit](https://git.colony.technology/qbit) registers.

## layout

```text
demos/
├─ water/   glass, liquid pour, impact fracture, and exact rewind
├─ beach/   shallow-water shoreline, sculpted sand, live sun, and rewind
├─ brot/    eight fractal families with deep zoom and reversible flight
├─ fluid/   65,536-particle waterfall with zero-rebuild reversal
└─ assets/  canonical mathematical mark
```

## license

mit license. see `LICENSE`.
