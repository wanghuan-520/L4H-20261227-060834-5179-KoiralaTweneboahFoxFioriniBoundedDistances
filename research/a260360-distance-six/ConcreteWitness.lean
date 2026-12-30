import Conditional
import PrimeWitnesses

theorem A260360.fourPrimes_at_1520 : A260360.FourPrimes 1520 :=
  ⟨prime_60923869823, prime_60923869829, prime_121847739647, prime_121847739659⟩

theorem A260360.checked_consecutive_pair :
    ∃ i, Nat.nth Nat.Prime i = 121847739647 ∧
      Nat.nth Nat.Prime (i + 1) = 121847739659 ∧ shiftedDistance (i + 1) = 6 := by
  obtain ⟨i, hi, hj⟩ := A260360.consecutive_on_pattern 1520 A260360.fourPrimes_at_1520
  exact ⟨i, hi, hj, A260360.distance_on_pattern 1520 i A260360.fourPrimes_at_1520 hi hj⟩

#print axioms A260360.checked_consecutive_pair
