module

public import Erdos361.UpperBound.Rows.Row2.Small
import Erdos361.UpperBound.Rows.T6.DenseWidths
import Mathlib.Tactic.NormNum

/-! # Dense-prefix exclusion at the Row 2 join -/

@[expose] public section

namespace Erdos361.Row2

open T6

/-- On multiples of `4620`, the conductor and checked inherited widths give the
sparse-prefix estimate for every excess profile at the join. -/
theorem sparsePrefix : SparsePrefixGate := by
  intro U S P a hP hS _ _ hex t ht₀ ht₁
  apply le_of_not_gt
  intro hbig
  obtain ⟨d, hd₀, hd₁, hnot, htail⟩ := denseConductor_of_large_prefix hP
    (hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1) ht₀
    (ht₁.trans (by norm_num [cutoff])) hbig
  obtain ⟨b, u, E, hb₀, hb₁, hbd, hgcd, hu, hE, hadm, hrealize⟩ := denseLabels_of_conductor hP
    (s := cutoff) (by norm_num [cutoff]) (by norm_num [cutoff]) hd₀ hd₁ (hS.mono fun _ h => h.1) hnot htail
  have hcap := inheritedDenseProfile_le hP (s := cutoff) (by norm_num [Row20.left, cutoff])
    hd₀ hd₁ hb₀ hb₁ hbd (by rwa [Nat.gcd_comm]) hu hE hadm htail hrealize
  exact hex.not_ge (by
    norm_num [cutoff, bound, Erdos361.Certificates.Dense.anchor, Erdos361.Certificates.Dense.benchmark] at hcap ⊢
    exact hcap)

end Erdos361.Row2
