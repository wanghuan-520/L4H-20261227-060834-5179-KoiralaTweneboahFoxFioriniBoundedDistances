import Target
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

namespace A260360

def seed : ℕ := 14390303

def modulus : ℕ := 40072026

def q (t : ℕ) : ℕ := seed + modulus * t

def FourPrimes (t : ℕ) : Prop :=
  (q t).Prime ∧ (q t + 6).Prime ∧ (2 * q t + 1).Prime ∧ (2 * q t + 13).Prime

private theorem intermediate_composite (t s : ℕ) (hlo : 1 < s) (hhi : s < 13) :
    ¬(2 * q t + s).Prime := by
  have hq : 31 < q t := by unfold q seed modulus; omega
  have obstruct (p : ℕ) (hp : p.Prime) (base : p ∣ 2 * seed + s)
      (period : p ∣ 2 * modulus) (hlt : p < 2 * q t + s) :
      ¬(2 * q t + s).Prime := by
    intro hprime
    have hd : p ∣ 2 * q t + s := by
      have hrewrite : 2 * q t + s = (2 * seed + s) + (2 * modulus) * t := by
        simp only [q, Nat.mul_add, Nat.mul_assoc]
        omega
      rw [hrewrite]
      exact dvd_add base (dvd_mul_of_dvd_left period t)
    exact (Nat.ne_of_lt hlt) ((Nat.Prime.dvd_iff_eq hprime hp.ne_one).mp hd).symm
  interval_cases s
  all_goals first
    | exact obstruct 2 (by decide) (by decide) (by decide) (by omega)
    | exact obstruct 17 (by decide) (by decide) (by decide) (by omega)
    | exact obstruct 19 (by decide) (by decide) (by decide) (by omega)
    | exact obstruct 23 (by decide) (by decide) (by decide) (by omega)
    | exact obstruct 29 (by decide) (by decide) (by decide) (by omega)
    | exact obstruct 31 (by decide) (by decide) (by decide) (by omega)

theorem consecutive_on_pattern (t : ℕ) (h : FourPrimes t) :
    ∃ i, Nat.nth Nat.Prime i = 2 * q t + 1 ∧
      Nat.nth Nat.Prime (i + 1) = 2 * q t + 13 := by
  let i := Nat.count Nat.Prime (2 * q t + 1)
  have hi : Nat.nth Nat.Prime i = 2 * q t + 1 := Nat.nth_count h.2.2.1
  have hlt : Nat.nth Nat.Prime i < 2 * q t + 13 := by rw [hi]; omega
  have hle : Nat.nth Nat.Prime (i + 1) ≤ 2 * q t + 13 :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime h.2.2.2).mpr hlt
  refine ⟨i, hi, Nat.le_antisymm hle (Nat.le_of_not_gt ?_)⟩
  intro hupper
  have hlower : 2 * q t + 1 < Nat.nth Nat.Prime (i + 1) := by
    rw [← hi]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  let s := Nat.nth Nat.Prime (i + 1) - 2 * q t
  have hs : 2 * q t + s = Nat.nth Nat.Prime (i + 1) := by omega
  exact intermediate_composite t s (by omega) (by omega)
    (hs ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1))

private theorem largest_of_two_mul_prime {p : ℕ} (hp : p.Prime) :
    (2 * p).primeFactors.sup id = p := by
  rw [Nat.primeFactors_mul (by decide) hp.ne_zero, (Nat.prime_two.primeFactors), hp.primeFactors,
    Finset.sup_union, Finset.sup_singleton, Finset.sup_singleton]
  exact max_eq_right hp.two_le

theorem distance_on_pattern (t i : ℕ) (h : FourPrimes t)
    (hi : Nat.nth Nat.Prime i = 2 * q t + 1)
    (hj : Nat.nth Nat.Prime (i + 1) = 2 * q t + 13) :
    shiftedDistance (i + 1) = 6 := by
  unfold shiftedDistance shiftedLargest
  simp only [Nat.add_sub_cancel, hi, hj]
  have hshift : 2 * q t + 13 - 1 = 2 * (q t + 6) := by omega
  rw [hshift, largest_of_two_mul_prime h.1, largest_of_two_mul_prime h.2.1,
    Nat.dist_eq_sub_of_le (show q t ≤ q t + 6 by omega)]
  omega

theorem target_of_unbounded_pattern
    (hunbounded : ∀ T : ℕ, ∃ t : ℕ, T < t ∧ FourPrimes t) : wishpool_target_prop := by
  refine ⟨7, by decide, ?_⟩
  intro N
  obtain ⟨t, ht, hprime⟩ := hunbounded (Nat.nth Nat.Prime (N + 1))
  obtain ⟨i, hi, hj⟩ := consecutive_on_pattern t hprime
  have hq : t ≤ q t := by unfold q seed modulus; omega
  have hnth : Nat.nth Nat.Prime (N + 1) < Nat.nth Nat.Prime i := by rw [hi]; omega
  have hindex : N + 1 < i :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hnth
  exact ⟨i + 1, by omega, by omega, by rw [distance_on_pattern t i hprime hi hj]; decide⟩

private def intercept (j : Fin 4) : ℕ :=
  if j = 0 then seed else if j = 1 then seed + 6 else
    if j = 2 then 2 * seed + 1 else 2 * seed + 13

private def slope (j : Fin 4) : ℕ :=
  if j < 2 then modulus else 2 * modulus

private def form (j : Fin 4) (t : ℕ) : ℕ :=
  intercept j + slope j * t

private theorem form_values (t : ℕ) :
    form 0 t = q t ∧ form 1 t = q t + 6 ∧
      form 2 t = 2 * q t + 1 ∧ form 3 t = 2 * q t + 13 := by
  simp [form, intercept, slope, q, seed, modulus]
  omega

private theorem period_primes {p : ℕ} (hp : p.Prime) (h : p ∣ 2 * modulus) :
    2 = p ∨ 3 = p ∨ 17 = p ∨ 19 = p ∨ 23 = p ∨ 29 = p ∨ 31 = p := by
  rw [show 2 * modulus = 2 * (2 * (3 * (17 * (19 * (23 * (29 * 31)))))) by decide] at h
  simp only [hp.dvd_mul,
    (show Nat.Prime 2 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 3 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 17 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 19 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 23 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 29 by decide).dvd_iff_eq hp.ne_one,
    (show Nat.Prime 31 by decide).dvd_iff_eq hp.ne_one,
    ← or_assoc, or_self] at h
  aesop

private theorem slope_dvd_period (j : Fin 4) : slope j ∣ 2 * modulus := by
  fin_cases j <;> decide

private theorem avoid_when_dvd_period {p : ℕ} (hp : p.Prime) (h : p ∣ 2 * modulus)
    (j : Fin 4) : ¬p ∣ form j 0 := by
  rcases period_primes hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases j <;> decide

private theorem avoid_when_not_dvd_period {p : ℕ} (hp : p.Prime)
    (hperiod : ¬p ∣ 2 * modulus) : ∃ t : Fin 5, ∀ j : Fin 4, ¬p ∣ form j t.val := by
  classical
  have hlarge : 4 < p := by
    have htwo := hp.two_le
    by_contra! hle
    interval_cases p
    · exact hperiod (by decide)
    · exact hperiod (by decide)
    · exact (by decide : ¬Nat.Prime 4) hp
  by_contra! hbad
  choose bad hbad using hbad
  have unique (j : Fin 4) (u v : Fin 5) (hlt : u.val < v.val)
      (hu : p ∣ form j u.val) (hv : p ∣ form j v.val) : False := by
    have hdiff : p ∣ slope j * (v.val - u.val) := by
      have hd := Nat.dvd_sub hv hu
      unfold form at hd
      simpa only [Nat.add_sub_add_left, Nat.mul_sub] using hd
    have hn := hp.dvd_or_dvd hdiff
    rcases hn with hs | hgap
    · exact hperiod (dvd_trans hs (slope_dvd_period j))
    · have hle := Nat.le_of_dvd (by omega : 0 < v.val - u.val) hgap
      have hvlt := v.isLt
      omega
  have hinj : Function.Injective bad := by
    intro u v huv
    by_contra hne
    have hv : p ∣ form (bad u) v.val := by rw [huv]; exact hbad v
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact unique (bad u) u v hlt (hbad u) hv
    · exact unique (bad u) v u hgt hv (hbad u)
  have hcard := Fintype.card_le_of_injective bad hinj
  simp at hcard

theorem locally_admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, t < 5 ∧ ¬p ∣ q t ∧ ¬p ∣ q t + 6 ∧
      ¬p ∣ 2 * q t + 1 ∧ ¬p ∣ 2 * q t + 13 := by
  have avoid : ∃ t : Fin 5, ∀ j : Fin 4, ¬p ∣ form j t.val := by
    by_cases hdvd : p ∣ 2 * modulus
    · exact ⟨0, avoid_when_dvd_period hp hdvd⟩
    · exact avoid_when_not_dvd_period hp hdvd
  obtain ⟨t, ht⟩ := avoid
  obtain ⟨h0, h1, h2, h3⟩ := form_values t.val
  exact ⟨t.val, t.isLt, h0 ▸ ht 0, h1 ▸ ht 1, h2 ▸ ht 2, h3 ▸ ht 3⟩

end A260360

#print axioms A260360.consecutive_on_pattern
#print axioms A260360.distance_on_pattern
#print axioms A260360.target_of_unbounded_pattern

#print axioms A260360.locally_admissible
