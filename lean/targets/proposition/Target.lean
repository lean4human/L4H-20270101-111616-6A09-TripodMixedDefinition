import Mathlib

open scoped BigOperators PowerSeries.WithPiTopology

noncomputable def tripodSourceInverse (sign : ℤ) (exponent : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C sign * PowerSeries.X ^ exponent) 1

noncomputable def tripodSourceSummand (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (p : ℕ × ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * p.1 + rightWeight * p.2) *
    (∏ j ∈ Finset.range p.1, tripodSourceInverse a (base * (j + 1))) *
    (∏ j ∈ Finset.range p.2, tripodSourceInverse b (base * (j + 1))) *
    (∏' j : ℕ, tripodSourceInverse c (base * (p.1 + p.2 + j) + 1))

noncomputable def tripodSourceSeries (base leftWeight rightWeight : ℕ) (a b c : ℤ) :
    PowerSeries ℤ :=
  ∑' p : ℕ × ℕ, tripodSourceSummand base leftWeight rightWeight a b c p
/-- In degree t the inverse of 1 - sign * X^step contributes sign^(t/step)
exactly when step divides t. All steps used below are positive. -/
noncomputable def tripodGeometric (sign : ℤ) (step : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0

/-- Truncate the formal series past the requested degree. base is the
side-factor spacing; leftWeight and rightWeight govern the leading monomial. -/
noncomputable def tripodTrunc (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (degree : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.range (degree + 1), ∑ n ∈ Finset.range (degree + 1),
    (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * n) *
    (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
    (∏ j ∈ Finset.range n, tripodGeometric b (base * (j + 1))) *
    (∏ j ∈ Finset.range (degree + 1), tripodGeometric c (base * (m + n + j) + 1))

noncomputable def tripodCoeff (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (degree : ℕ) : ℤ :=
  PowerSeries.coeff degree (tripodTrunc base leftWeight rightWeight a b c degree)

noncomputable def tripodWeightedCoeff (base leftWeight rightWeight productStep : ℕ)
    (a b c : ℤ) (degree : ℕ) : ℤ :=
  PowerSeries.coeff degree
    ((∏ j ∈ Finset.range (degree + 1),
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (productStep * (j + 1)))) *
      tripodTrunc base leftWeight rightWeight a b c degree)

def wishpool_target_prop : Prop :=
  ∀ (a b c : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
    ∀ (n cutoff : ℕ), n ≤ cutoff →
      (tripodSourceSeries 2 1 2 a b c).coeff n = (tripodTrunc 2 1 2 a b c cutoff).coeff n
