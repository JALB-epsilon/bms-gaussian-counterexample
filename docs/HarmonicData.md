# The remaining harmonic construction

The top-level theorem in [Reductions.lean](../Reductions.lean) has the form

```lean
theorem theorem11_of_harmonics
    (hH : ∀ᶠ j : ℕ in atTop, HarmonicConstruction j) : Theorem11
```

The notation `∀ᶠ j : ℕ in atTop` means “for every sufficiently large natural number $j$.” The theorem uses `hH` as an argument. One must still construct witnesses with all of the following properties **at the same time**. The choice is made before the scale $\sigma$ is taken large in the proof of Theorem 1.1.

## A probability on the units

Fix $J=2j+1/2$, $p=2\log(5)/J$ and $\rho=e^{-p}$. The probability $\eta$ lives on the 5-adic units, the elements of $\mathbb Z_5$ with nonzero residue modulo 5. For every primitive residue of depth $s+1$, [`CylinderBounds`](../PoissonLaw.lean) requires its mass to lie between $\mathrm{lo}\,5^{-(s+1)}$ and $\mathrm{hi}\,5^{-(s+1)}$ with fixed positive constants. The construction needs a nonreal rate at some signed integer $m$ prime to 5. These are conditions on the auxiliary measure. The law of a step is a separate real probability measure constructed later.

## Cancellation at the centers

[`AtomicMellin.padicZ`](../Mellin.lean) forms the logarithmic rate $Z(m)$ from the characters of all the primitive residue classes. The complex displacement is $h(m)=p^{-1}\log(Z(m)/Z_*)$, where $Z_*$ is the rate for uniform units. [`ReturnBridge.PowerData`](../ReturnBridge.lean) requires

$$
F_k=\sum_{5\nmid m}\frac{\exp\{(-2\log 5+2\pi i k)h(m)\}}{m^2}
=\begin{cases}\lambda & k=0,\\0&k\ne0.\end{cases}
$$

The input includes $\lambda>0$. The zero mode sets the size of the power law. A surviving nonzero mode would produce an oscillation in logarithmic time. The [Mellin proof](MellinGuide.md) gives the transform identity. Realizing its prescribed Fourier coefficients by a positive $\eta$ is a separate existence step.

## Correction inside each interval

For complex $z$ close to zero, the change in logarithmic displacement $D(z,g,m)$ must obey

$$
|D(z,g,m)|\le K |z|^2 (1+|g|)^{-2}.
$$

The neighborhood must be uniform in the integer level $g$ and the site $m$. The same $D$ must make [`ContinuousMellin.Q`](../ContinuousMellin.lean) vanish at every real frequency $\xi$. The definition uses a real shift $U$ and a nonvanishing envelope $B(\xi)$. This equation accounts for the inverse-square weights away from the interval centers. The condition at integer frequencies alone cannot establish the interval formula.

## Taking the transform back to probabilities

For each nonnegative level, [`SectionTen.Grid` and `SectionTen.SamplesOn`](../SectionTen.lean) request disjoint congruence classes with a reflection pairing. The correction is constant on each class, zero elsewhere, holomorphic and even on a common disk, and conjugate on paired classes for real offsets. The class bounds $W_i$ must satisfy

$$
\sum_i W_i\,\rho^{-\mathrm{level}(i)}<\infty.
$$

This weighted sum controls the inverse transform relative to the mass of **each** residue. The masses decrease to zero, so an absolute error bound alone would lose positivity. [`SectionTen.returns`](../SectionTen.lean) takes these data to Lemma 2.1.

## Reading the status

[ReadTheorem.lean](ReadTheorem.lean) prints every field of the hypothesis. The proof of the main implication needs the existence of all of these witnesses. Verifying a fixed-point theorem, a transform identity or a positivity estimate separately does not automatically supply compatible witnesses.
