import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

private theorem cast_pow_val (n a e : ℕ) :
    ((a : ZMod n) ^ e).val = Nat.powMod a e n := by
  rw [Nat.powMod_def, ← ZMod.val_natCast]
  simp

private theorem prime_dvd_prod {q : ℕ} (hq : q.Prime) (factors : List ℕ) :
    q ∣ factors.prod → ∃ r ∈ factors, q ∣ r := by
  induction factors with
  | nil => simp [hq.not_dvd_one]
  | cons p rest ih =>
    rw [List.prod_cons, hq.dvd_mul]
    rintro (hd | hd)
    · exact ⟨p, by simp, hd⟩
    · obtain ⟨r, hr, hd⟩ := ih hd
      exact ⟨r, by simp [hr], hd⟩

private theorem lucas_list (n a : ℕ) (factors : List ℕ) [NeZero n]
    (hf : factors.prod = n - 1) (hp : ∀ p ∈ factors, p.Prime)
    (h1 : Nat.powMod a (n-1) n = 1 % n)
    (h2 : ∀ p ∈ factors, Nat.powMod a ((n-1)/p) n ≠ 1 % n) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · apply ZMod.val_injective n
    rw [cast_pow_val, ZMod.val_one_eq_one_mod, h1]
  · intro q hq hd he
    rw [← hf] at hd
    obtain ⟨p, hmem, hdiv⟩ := prime_dvd_prod hq factors hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hdiv
    subst q
    apply h2 p hmem
    simpa only [cast_pow_val, ZMod.val_one_eq_one_mod] using congrArg ZMod.val he

theorem prime_20771 : Nat.Prime 20771 := by
  apply lucas_list 20771 2 [2, 5, 31, 67] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_166169 : Nat.Prime 166169 := by
  apply lucas_list 166169 3 [2, 2, 2, 20771] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (first | exact prime_20771 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_30553 : Nat.Prime 30553 := by
  apply lucas_list 30553 5 [2, 2, 2, 3, 19, 67] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_183319 : Nat.Prime 183319 := by
  apply lucas_list 183319 3 [2, 3, 30553] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (first | exact prime_30553 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

theorem prime_60923869823 : Nat.Prime 60923869823 := by
  apply lucas_list 60923869823 5 [2, 166169, 183319] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (first | exact prime_166169 | exact prime_183319 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

theorem prime_5689 : Nat.Prime 5689 := by
  apply lucas_list 5689 11 [2, 2, 2, 3, 3, 79] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_159293 : Nat.Prime 159293 := by
  apply lucas_list 159293 2 [2, 2, 7, 5689] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (first | exact prime_5689 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_1911517 : Nat.Prime 1911517 := by
  apply lucas_list 1911517 2 [2, 2, 3, 159293] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (first | exact prime_159293 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_15230967457 : Nat.Prime 15230967457 := by
  apply lucas_list 15230967457 7 [2, 2, 2, 2, 2, 3, 83, 1911517] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_1911517 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem prime_60923869829 : Nat.Prime 60923869829 := by
  apply lucas_list 60923869829 2 [2, 2, 15230967457] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (first | exact prime_15230967457 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

theorem prime_121847739647 : Nat.Prime 121847739647 := by
  apply lucas_list 121847739647 5 [2, 60923869823] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (first | exact prime_60923869823 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

theorem prime_121847739659 : Nat.Prime 121847739659 := by
  apply lucas_list 121847739659 2 [2, 60923869829] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (first | exact prime_60923869829 | norm_num)
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

#print axioms prime_121847739647
#print axioms prime_121847739659
