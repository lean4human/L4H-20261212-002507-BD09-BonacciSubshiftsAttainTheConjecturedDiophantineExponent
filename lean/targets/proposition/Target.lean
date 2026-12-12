import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    let positiveSize : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
    let directive (k : ℕ) : Fin d := ⟨k % d, Nat.mod_lt k positiveSize⟩
    let factor (word : ℕ → Fin d) (start length : ℕ) : List (Fin d) :=
      (List.range length).map (fun j => word (start + j))
    let rightPalindromicClosure (w v : List (Fin d)) : Prop :=
      w <+: v ∧ v.reverse = v ∧
        ∀ candidate : List (Fin d),
          w <+: candidate → candidate.reverse = candidate → v.length ≤ candidate.length
    let admissible (word : ℕ → Fin d) (rho : ℝ) : Prop :=
      ∀ threshold : ℕ, ∃ u p length : ℕ,
        threshold ≤ u + length ∧ 0 < p ∧ p ≤ length ∧
          (∀ j : ℕ, j < length → word (u + j) = word (u + j % p)) ∧
          rho ≤ ((u + length : ℕ) : ℝ) / ((u + p : ℕ) : ℝ)
    ∃ zeta : ℝ,
      0 < zeta ∧ zeta ^ d = Finset.sum (Finset.range d) (fun k => zeta ^ k) ∧
        ∃ (central : ℕ → List (Fin d)) (standard word : ℕ → Fin d),
          central 0 = [] ∧
            (∀ k : ℕ,
              rightPalindromicClosure (central k ++ [directive k]) (central (k + 1))) ∧
            (∀ k : ℕ, central k = factor standard 0 (central k).length) ∧
            (∀ i length : ℕ, ∃ j : ℕ, factor word i length = factor standard j length) ∧
            sSup {r : EReal | ∃ rho : ℝ, r = (rho : EReal) ∧ admissible word rho} =
              ((2 + 1 / (zeta ^ d - zeta) : ℝ) : EReal)
