module

public import Erdos361.Certificates.Row25Missing13.CensusSound
public import Erdos361.Certificates.Row25Missing13.WidthSound
import Erdos361.Certificates.Row25Missing13.CensusCases

/-! # The missing-thirteen order floor for row 25 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25Missing13

open CensusKernel
open Row0Missing13.CensusKernel (decode decode_maskOf power_four)

/-- Every mask with a width tree satisfies the width bound. -/
private theorem widthMasks_sound {e b mask : ℕ} [NeZero e] (hm : mask ∈ widthMasks e b) :
    MaskBound e b mask := by
  unfold widthMasks at hm
  obtain ⟨⟨d, c, value⟩, hc, he⟩ := List.mem_filterMap.mp hm
  cases hb : (Nat.beq d e && Nat.beq c b) with
  | false => simp [hb] at he
  | true =>
    simp only [hb, Bool.cond_true, Option.some.injEq] at he
    obtain ⟨hd, hcb⟩ : d = e ∧ c = b := by simpa [Nat.beq_eq] using hb
    subst d c value
    obtain ⟨support, tree, hmask, hs, htree⟩ := widthCases_sound hc
    have hs' : ∀ r ∈ support, r < e := by
      simpa only [List.all_eq_true, Nat.blt_eq] using hs
    intro s a w hlo hhi hne ha hw
    have hA := decode_maskOf (e := e) support hs'
    rw [hmask] at hA
    exact widthTree_sound hlo hhi hA hne hs' hw ha htree

/-- In every normalized bounded quotient of a multiple of `4620`, an aperiodic fourfold that
omits the target forces the row-25 width bound `e * (3s - 1/4)/13` at every cutoff `s` of the
row. -/
theorem missing13_width_bound {e b : ℕ} [NeZero e] {s : ℝ} {A : Finset (ZMod e)} {a : ℝ}
    {w : ZMod e → ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200) (he : e ≤ 63) (hb : 0 < b)
    (hbe : b < e) (hdvd : b ∣ e) (hgcd : Nat.gcd e 4620 ∣ b) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (b : ZMod e) ∉ (A + A) + (A + A))
    (haper : Aperiodic ((A + A) + (A + A)))
    (ha : minimum ≤ a) (hw : WidthsHold s A (b : ZMod e) a w) :
    ∑ z ∈ A, w z ≤ e * bound s := by
  obtain ⟨levels, hcheck⟩ := censusCases_sound (mem_pairs he hb hbe hdvd hgcd)
  rw [← power_four A] at hmiss haper
  exact check_sound hlo hhi hbe hgcd h0 hmiss haper hw ha (fun _ hm => widthMasks_sound hm)
    hcheck

end Erdos361.Certificates.Row25Missing13
