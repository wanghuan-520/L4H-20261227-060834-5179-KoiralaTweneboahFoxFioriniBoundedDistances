import CofactorConstraints
import Target

namespace A260360

private theorem prime_from_sup {m : ℕ} (h : 3 < m.primeFactors.sup id) :
    (m.primeFactors.sup id).Prime ∧ m.primeFactors.sup id ∣ m := by
  have hnonempty : m.primeFactors.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sup_empty] at h
    norm_num at h
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup m.primeFactors hnonempty id
  have hp' := Nat.mem_primeFactors.mp hp
  rw [he]
  exact ⟨hp'.1, hp'.2.1⟩

/-- A necessary condition written in terms of the frozen one-based sequence. -/
theorem indexed_cofactor_constraints (n : ℕ) (hn : 2 ≤ n)
    (hP : 3 < shiftedLargest n) (hQ : 3 < shiftedLargest (n + 1)) :
    let p := Nat.nth Nat.Prime (n - 1)
    let q := Nat.nth Nat.Prime n
    let P := shiftedLargest n
    let Q := shiftedLargest (n + 1)
    let a := (p - 1) / P
    let b := (q - 1) / Q
    (a = b ∧ 12 ∣ q - p) ∨
      (a ≠ b ∧ 2 * P * Q ≤ (q - p) * P + shiftedDistance n * (p - 1) ∧
        2 * P * Q ≤ (q - p) * Q + shiftedDistance n * (q - 1)) := by
  dsimp
  let p := Nat.nth Nat.Prime (n - 1)
  let q := Nat.nth Nat.Prime n
  let P := shiftedLargest n
  let Q := shiftedLargest (n + 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hpq : p < q := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hpne : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hP' : 3 < (p - 1).primeFactors.sup id := hP
  have hQ' : 3 < (q - 1).primeFactors.sup id := by
    simpa [q, shiftedLargest] using hQ
  obtain ⟨hprimeP, hdP⟩ := prime_from_sup hP'
  obtain ⟨hprimeQ, hdQ⟩ := prime_from_sup hQ'
  have h3p : 3 < p := by
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hdP
    omega
  have hfp : p - 1 = (p - 1) / P * P := (Nat.div_mul_cancel hdP).symm
  have hfq : q - 1 = (q - 1) / Q * Q := by
    unfold Q shiftedLargest
    rw [Nat.add_sub_cancel]
    exact (Nat.div_mul_cancel hdQ).symm
  have hprimeQ' : Q.Prime := by simpa [Q, q, shiftedLargest] using hprimeQ
  exact shifted_prime_pair hp hq hprimeP hprimeQ' hP hQ hpq hfp hfq h3p

#print axioms A260360.indexed_cofactor_constraints

end A260360
