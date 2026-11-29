import Mathlib

/-!
# Is x³ + a⁻¹Tr(a³x⁹) never CCZ-equivalent to a permutation in even dimension?

Source: https://doi.org/10.21203/rs.3.rs-11410600/v1
Posed by: Emanuele Bellini, Faruk Göloğlu, Jiří Pavlů (arXiv:2611.10269; Budaghyan–Carlet–Leander family)
Credit: @Rickxscz

Two maps `F, G : 𝔽_{2^n} → 𝔽_{2^n}` are CCZ-equivalent if some `𝔽₂`-affine permutation of
`𝔽_{2^n} × 𝔽_{2^n}` maps the graph `{(x, F x)}` onto the graph `{(x, G x)}`.
For `a ∈ 𝔽_{2^n}` with `a ≠ 0`, let `F_a(x) = x^3 + a⁻¹ Tr(a^3 x^9)`, where `Tr` is the
absolute trace `𝔽_{2^n} → 𝔽₂`.

Conjecture (Bellini, 2026): for every positive even `n` and every `a ≠ 0`, `F_a` is not
CCZ-equivalent to any permutation of `𝔽_{2^n}`.
-/

namespace OMA.S_aist_apn_x3_trace_ccz_permutation

/-- Two maps `F, G : 𝔽_{2^n} → 𝔽_{2^n}` are CCZ-equivalent if an `𝔽₂`-affine equivalence
of `𝔽_{2^n} × 𝔽_{2^n}` maps the graph of `F` onto the graph of `G`. -/
def IsCCZEquivalent (n : ℕ) (F G : GaloisField 2 n → GaloisField 2 n) : Prop :=
  ∃ A : (GaloisField 2 n × GaloisField 2 n) ≃ᵃ[ZMod 2] (GaloisField 2 n × GaloisField 2 n),
    A '' Set.range (fun x => (x, F x)) = Set.range (fun x => (x, G x))

/-- The Budaghyan–Carlet–Leander APN map `F_a(x) = x^3 + a⁻¹ Tr(a^3 x^9)` on `𝔽_{2^n}`,
using Mathlib's `Algebra.trace (ZMod 2) (GaloisField 2 n)` embedded back into `𝔽_{2^n}`. -/
noncomputable def bclMap (n : ℕ) (a x : GaloisField 2 n) : GaloisField 2 n :=
  x ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
    (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * x ^ 9))

/-- Bellini's conjecture (2026): for every positive even `n` and every nonzero `a ∈ 𝔽_{2^n}`,
`bclMap n a` is not CCZ-equivalent to any permutation of `𝔽_{2^n}`. -/
theorem main :
    ∀ (n : ℕ), 0 < n → Even n →
      ∀ (a : GaloisField 2 n), a ≠ 0 →
        ∀ (G : GaloisField 2 n → GaloisField 2 n), Function.Bijective G →
          ¬ IsCCZEquivalent n (bclMap n a) G := by
  sorry

end OMA.S_aist_apn_x3_trace_ccz_permutation
