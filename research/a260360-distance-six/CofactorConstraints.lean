import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

namespace A260360

private theorem dist_sub_bounds {P Q : ℕ} :
    (Q : ℤ) - P ≤ (Nat.dist P Q : ℤ) ∧ (P : ℤ) - Q ≤ (Nat.dist P Q : ℤ) := by
  rcases le_total P Q with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    constructor <;> omega
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    constructor <;> omega

/-- Distinct even cofactors force both displayed lower bounds. -/
theorem unequal_cofactor_inequalities {P Q a b h : ℕ}
    (ha : Even a) (hb : Even b) (hne : a ≠ b)
    (hgap : h + a * P = b * Q) :
    2 * P * Q ≤ h * P + Nat.dist P Q * (a * P) ∧
    2 * P * Q ≤ h * Q + Nat.dist P Q * (b * Q) := by
  have hbound := @dist_sub_bounds P Q
  have hd₀ : (0 : ℤ) ≤ (Nat.dist P Q : ℤ) := by positivity
  have hah : (0 : ℤ) ≤ a := by positivity
  have hbh : (0 : ℤ) ≤ b := by positivity
  have hh : (0 : ℤ) ≤ h := by positivity
  have hP : (0 : ℤ) ≤ P := by positivity
  have hQ : (0 : ℤ) ≤ Q := by positivity
  have hgap' : (h : ℤ) + a * P = b * Q := by exact_mod_cast hgap
  have hdiff : (2 : ℤ) ≤ (b : ℤ) - a ∨ (2 : ℤ) ≤ (a : ℤ) - b := by
    rcases ha with ⟨k, hk⟩
    rcases hb with ⟨l, hl⟩
    omega
  have hfirst : (2 : ℤ) * Q ≤ h + (Nat.dist P Q : ℤ) * a := by
    rcases hdiff with hba | hab
    · have hmul := mul_le_mul_of_nonneg_right hba hQ
      have hd := mul_le_mul_of_nonneg_right hbound.2 hah
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_right hab hQ
      have hd := mul_le_mul_of_nonneg_right hbound.1 hah
      nlinarith
  have hsecond : (2 : ℤ) * P ≤ h + (Nat.dist P Q : ℤ) * b := by
    rcases hdiff with hba | hab
    · have hmul := mul_le_mul_of_nonneg_right hba hP
      have hd := mul_le_mul_of_nonneg_right hbound.2 hbh
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_right hab hP
      have hd := mul_le_mul_of_nonneg_right hbound.1 hbh
      nlinarith
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hfirst hP
    have goal : (2 : ℤ) * P * Q ≤ h * P + (Nat.dist P Q : ℤ) * (a * P) := by
      linear_combination hmul
    exact_mod_cast goal
  · have hmul := mul_le_mul_of_nonneg_right hsecond hQ
    have goal : (2 : ℤ) * P * Q ≤ h * Q + (Nat.dist P Q : ℤ) * (b * Q) := by
      linear_combination hmul
    exact_mod_cast goal

private theorem prime_mod_three_nonzero {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    p % 3 ≠ 0 := by
  intro hm
  exact hne ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hm))

/-- For an equal cofactor and four primes greater than three, the positive
outer prime gap is a multiple of twelve. -/
theorem equal_cofactor_twelve_dvd {P Q a h : ℕ}
    (hP : P.Prime) (hQ : Q.Prime) (h3P : 3 < P) (h3Q : 3 < Q)
    (haP : (a * P + 1).Prime) (haQ : (a * Q + 1).Prime)
    (h3aP : 3 < a * P + 1) (h3aQ : 3 < a * Q + 1)
    (ha : Even a) (hgap : h + a * P = a * Q) :
    12 ∣ h := by
  have hoP := hP.eq_two_or_odd.resolve_left (by omega)
  have hoQ := hQ.eq_two_or_odd.resolve_left (by omega)
  have h3P' := prime_mod_three_nonzero hP (by omega)
  have h3Q' := prime_mod_three_nonzero hQ (by omega)
  have h3aP' := prime_mod_three_nonzero haP (by omega)
  have h3aQ' := prime_mod_three_nonzero haQ (by omega)
  rw [Nat.add_mod _ _ 3, Nat.mul_mod a P 3] at h3aP'
  rw [Nat.add_mod _ _ 3, Nat.mul_mod a Q 3] at h3aQ'
  have hmod3 : 3 ∣ a ∨ P % 3 = Q % 3 := by
    by_cases hm : a % 3 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hm)
    · right
      have ha3 : a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hP3 : P % 3 < 3 := Nat.mod_lt _ (by decide)
      have hQ3 : Q % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases hma : a % 3 <;>
        interval_cases hmP : P % 3 <;>
        interval_cases hmQ : Q % 3 <;> simp_all
  have ha_pos : 0 < a := by
    by_contra! hh
    have he : a = 0 := by omega
    simp [he] at h3aP
  have hPQ : P ≤ Q := by
    by_contra! hn
    have ht := Nat.mul_lt_mul_of_pos_left hn ha_pos
    omega
  have hfactor : h = a * (Q - P) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hevenD : Even (Q - P) := ⟨(Q - P) / 2, by omega⟩
  have h4 : 4 ∣ h := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hevenD
    refine ⟨u * v, ?_⟩
    rw [hfactor, hu, hv]
    ring
  have h3 : 3 ∣ h := by
    rw [hfactor]
    rcases hmod3 with hd | hd
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hcop : Nat.Coprime 4 3 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h4 h3

private theorem even_cofactor {a P : ℕ} (h : (a * P + 1).Prime) (hgt : 3 < a * P + 1)
    (hP : P.Prime) (hgtP : 3 < P) : Even a := by
  have ho := h.eq_two_or_odd.resolve_left (by omega)
  have hoP := hP.eq_two_or_odd.resolve_left (by omega)
  rw [Nat.add_mod _ _ 2, Nat.mul_mod a P 2, hoP] at ho
  have ham : a % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨a / 2, ?_⟩
  interval_cases he : a % 2
  · omega
  · simp_all

/-- The arithmetic constraints apply after factoring the two shifted primes.
The factors may in particular be the largest factors of consecutive primes. -/
theorem shifted_prime_pair {p q P Q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hP : P.Prime) (hQ : Q.Prime) (h3P : 3 < P) (h3Q : 3 < Q)
    (hpq : p < q) (hfactorP : p - 1 = a * P) (hfactorQ : q - 1 = b * Q)
    (h3p : 3 < p) :
    (a = b ∧ 12 ∣ q - p) ∨
      (a ≠ b ∧ 2 * P * Q ≤ (q - p) * P + Nat.dist P Q * (p - 1) ∧
        2 * P * Q ≤ (q - p) * Q + Nat.dist P Q * (q - 1)) := by
  have hp' : p = a * P + 1 := by omega
  have hq' : q = b * Q + 1 := by omega
  have ha := even_cofactor (hp' ▸ hp) (hp' ▸ h3p) hP h3P
  have hb := even_cofactor (hq' ▸ hq) (hq' ▸ (show 3 < q by omega)) hQ h3Q
  have hgap : q - p + a * P = b * Q := by omega
  by_cases h : a = b
  · subst b
    exact Or.inl ⟨rfl, equal_cofactor_twelve_dvd hP hQ h3P h3Q
      (hp' ▸ hp) (hq' ▸ hq) (hp' ▸ h3p) (hq' ▸ (show 3 < q by omega)) ha hgap⟩
  · exact Or.inr ⟨h, by simpa [hfactorP, hfactorQ] using unequal_cofactor_inequalities ha hb h hgap⟩

private def consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ k ∈ List.range q, p < k → ¬ k.Prime

private def largest (n : ℕ) : ℕ := n.primeFactors.sup id

theorem sharp_unequal_example :
    consecutive 23 29 ∧ largest 22 = 11 ∧ largest 28 = 7 ∧
      22 / 11 = 2 ∧ 28 / 7 = 4 ∧
      2 * 11 * 7 = (29 - 23) * 11 + Nat.dist 11 7 * 22 := by
  unfold consecutive largest
  decide +kernel

theorem sharp_equal_example :
    consecutive 467 479 ∧ largest 466 = 233 ∧ largest 478 = 239 ∧
      466 / 233 = 2 ∧ 478 / 239 = 2 ∧ 479 - 467 = 12 := by
  unfold consecutive largest
  decide +kernel

#print axioms A260360.unequal_cofactor_inequalities
#print axioms A260360.equal_cofactor_twelve_dvd
#print axioms A260360.shifted_prime_pair
#print axioms A260360.sharp_unequal_example
#print axioms A260360.sharp_equal_example

end A260360
