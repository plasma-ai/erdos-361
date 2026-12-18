module

public import Erdos361.UpperBound.Rows.Row3.EightKernel
public import Erdos361.UpperBound.Rows.Row26.TripledEightTails
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 3: two thin zero fibers at order eight -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A15

private theorem lt_of_complement_tail {S : AddSubmonoid ℕ} {n z k H d : ℕ} {p : ZMod d → Prop}
    (hom : n ∉ S) (hz : z ∈ S) (hres : p ((n : ZMod d) - (k : ZMod d) * z))
    (htail : ∀ w : ℕ, H ≤ w → p (w : ZMod d) → w ∈ S) : n < k * z + H := by
  by_contra! hle
  have hkz : k * z ≤ n := by omega
  have hw := htail (n - k * z) (by omega) (by rwa [Nat.cast_sub hkz, Nat.cast_mul])
  have hkz' : k * z ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hz k
  exact hom (by simpa [Nat.add_sub_of_le hkz] using S.add_mem hkz' hw)

private theorem oddMass_le_symmetric {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs : 1 / 4 ≤ s) (hus : u ≤ s) {q : ZMod 8}
    (hq : (4 : ZMod 8) * q = 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = q → n < 2 * z + 2 * V n) {μ : ℝ}
    (hμ : Tendsto (fun n => ((labelMembers (S n) ⌊s * n⌋₊ 8 q).card : ℝ) / n) U (𝓝 μ)) :
    8 * μ ≤ s - 1 / 4 := by
  have hθ : Tendsto (fun n : ℕ => |(V n : ℝ) - u * n| / n) U (𝓝 0) := by
    have h := (hV.sub_const u).abs
    rw [sub_self, abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [show (V n : ℝ) / n - u = ((V n : ℝ) - u * n) / n by field_simp, abs_div, abs_of_pos hn₀']
  have h := T6.labelWidth_le_radius (by decide : 0 < 8) (by decide : 2 ≤ 4) q (ρ := s - 1 / 4)
    (by linarith) (θ := fun n => |(V n : ℝ) - u * n|) hP.le_atTop hP.omits
    (hn.mono fun _ h => by simpa [h] using hq) (by
      filter_upwards [hfloor] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hlo : (n : ℝ) < 2 * z + 2 * V n := by exact_mod_cast hf z hzS hzr
      have hhi : (z : ℝ) ≤ s * n := (show (z : ℝ) ≤ ⌊s * n⌋₊ by exact_mod_cast hzT).trans
        (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
      have hθn := le_abs_self ((V n : ℝ) - u * n)
      have hab := abs_nonneg ((V n : ℝ) - u * n)
      have hun := mul_le_mul_of_nonneg_right hus (Nat.cast_nonneg (α := ℝ) n)
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> push_cast <;> linarith only [hlo, hhi, hθn, hab, hun]) hθ hμ
  push_cast at h
  linarith only [h]

private theorem thin_zero_count {S : AddSubmonoid ℕ} {x V C : ℕ} (hx : x ∈ S)
    (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hVC : V ≤ C)
    (hthin : x / 8 ≤ 2 * windowHoles S x 8 V 0) :
    (16 : ℝ) * (labelMembers S C 8 0).card ≤ 2 * C - V + x + 16 := by
  classical
  let M := labelMembers S C 8 0
  let L := M.filter (· ≤ V)
  let H := M.filter (V < ·)
  let Y := L.image (fun z : ℕ => (z : ZMod x))
  have hY : Y ⊆ (windowFiber S x 8 V 0).image (fun z : ℕ => (z : ZMod x)) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hzM, hzV⟩ := Finset.mem_filter.mp hz
    obtain ⟨-, hzS, hz₀⟩ := mem_labelMembers.mp hzM
    obtain ⟨w, hwW, hwS, hwz⟩ := exists_mem_lastWindow hx hx₀ hzS hzV
    refine Finset.mem_image.mpr ⟨w, ?_, hwz⟩
    unfold windowFiber
    refine Finset.mem_filter.mpr ⟨hwW, ?_, hwS⟩
    rw [← ZMod.cast_natCast hdiv w, hwz, ZMod.cast_natCast hdiv, hz₀]
  have hYcard : Y.card ≤ (windowFiber S x 8 V 0).card :=
    (Finset.card_le_card hY).trans Finset.card_image_le
  have hφ := card_windowFiber_le_div (S := S) (by decide : 0 < 8) hdiv V (0 : ZMod 8)
  unfold windowHoles at hthin
  have hYx : 16 * Y.card ≤ x := by
    have := Nat.mul_div_cancel' hdiv
    omega
  have hpart : M.card = L.card + H.card := by
    simpa only [M, L, H, not_le] using (Finset.card_filter_add_card_filter_not (s := M) (· ≤ V)).symm
  have hL : (x : ℤ) * L.card ≤ Y.card * ((V : ℤ) + x) := by
    have hsum : L.card = ∑ q ∈ Y, (L.filter fun z : ℕ => (z : ZMod x) = q).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz => Finset.mem_image_of_mem _ hz
    rw [hsum, Nat.cast_sum, Finset.mul_sum]
    calc
      _ ≤ ∑ _q ∈ Y, ((V : ℤ) + x) := by
        apply Finset.sum_le_sum
        intro q _
        have h := mul_card_le_of_modEq (F := L.filter fun z : ℕ => (z : ZMod x) = q)
          (A := 0) (B := V) (e := x)
          (fun z hz => ⟨Int.natCast_nonneg z, by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩)
          (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
            ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm))
        simpa only [sub_zero, max_eq_right (by positivity : (0 : ℤ) ≤ V + x)] using h
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hH : (8 : ℤ) * H.card ≤ (C : ℤ) - V + 8 := by
    have h := mul_card_le_of_modEq (F := H) (A := V) (B := C) (e := 8)
      (fun z hz => ⟨by exact_mod_cast (Finset.mem_filter.mp hz).2.le,
        by exact_mod_cast (mem_labelMembers.mp (Finset.mem_filter.mp hz).1).1.2⟩)
      (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
          (mem_labelMembers.mp (Finset.mem_filter.mp hw).1).2.2.symm))
    have hVC' : (V : ℤ) ≤ C := by exact_mod_cast hVC
    rwa [max_eq_right (by omega)] at h
  have hYx' : (16 : ℤ) * Y.card ≤ x := by exact_mod_cast hYx
  have hL' : (16 : ℤ) * L.card ≤ V + x := by
    have hx' : (0 : ℤ) < x := by exact_mod_cast hx₀
    refine le_of_mul_le_mul_left ?_ hx'
    have hgap : (0 : ℤ) ≤ V + x := by positivity
    nlinarith only [hL, mul_le_mul_of_nonneg_right hYx' hgap]
  have hM : (16 : ℤ) * M.card ≤ 2 * C - V + x + 16 := by
    rw [hpart, Nat.cast_add]
    linarith
  exact_mod_cast hM

private theorem orderEight_fine_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
    decide +kernel
  exact h r s hr hs hne hcomp

/-- A label-four member through `T ≤ 3n/5` avoids the complements of the fine zero lifts.
Those lifts leave at most `e/16` lifts of label four, so the members from `V` pack at step
sixteen. -/
private theorem label_four_count {S : AddSubmonoid ℕ} {n T V : ℕ} (hom : n ∉ S)
    (hbn : (n : ZMod 8) = 4) (hT : 5 * T ≤ 3 * n) (hzero : Row20.EightFineZero S n)
    (hlate : ∀ z ∈ labelMembers S T 8 4, V ≤ z) :
    (16 : ℝ) * (labelMembers S T 8 4).card ≤ T - ((min V T : ℕ) : ℝ) + 64 := by
  classical
  obtain ⟨e, F, he, he8, he64, heF, hF8, htail⟩ := hzero
  have : NeZero e := ⟨he.ne'⟩
  let M := labelMembers S T 8 4
  let L := M.image (fun z : ℕ => (z : ZMod e))
  have hL (q : ZMod e) (hq : q ∈ L) : (n : ZMod e) - q ∉ F := by
    intro hF
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨-, hzT⟩, hzS, -⟩ := mem_labelMembers.mp hz
    have hzn : z ≤ n := by omega
    have hw := htail (n - z) (by omega) (by rwa [Nat.cast_sub hzn])
    exact hom (by simpa [Nat.add_sub_of_le hzn] using S.add_mem hzS hw)
  let E := F ∪ L.image (fun q => (n : ZMod e) - q)
  let ψ := (ZMod.castHom he8 (ZMod 8)).toAddMonoidHom
  have hE : E.image ψ ⊆ {0} := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Finset.mem_singleton.mpr (hF8 q hq)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      have hz4 := (mem_labelMembers.mp hz).2.2
      refine Finset.mem_singleton.mpr ?_
      change (ZMod.castHom he8 (ZMod 8)) ((n : ZMod e) - z) = 0
      rw [map_sub, map_natCast, map_natCast, hbn, hz4, sub_self]
  have hcard := card_mul_card_le_card_image_mul ψ (ZMod.castHom_surjective he8) E
  simp only [ZMod.card] at hcard
  have hEcard : E.card = F.card + L.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (sub_right_injective)]
    exact Finset.disjoint_left.mpr fun q hq hq' => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
      exact hL p hp hq
  have hL16 : 16 * L.card ≤ e := by
    have h1 := (Finset.card_le_card hE).trans_eq (Finset.card_singleton 0)
    have h2 := (hcard.trans (Nat.mul_le_mul_right e h1)).trans_eq (one_mul e)
    omega
  have hfiber (q : ZMod e) :
      (e : ℤ) * (M.filter fun z : ℕ => (z : ZMod e) = q).card ≤ T - min V T + e := by
    have h := mul_card_le_of_modEq (F := M.filter fun z : ℕ => (z : ZMod e) = q)
      (A := (min V T : ℕ)) (B := T) (e := e) (fun z hz => by
        obtain ⟨hzM, -⟩ := Finset.mem_filter.mp hz
        exact ⟨by exact_mod_cast (min_le_left _ _).trans (hlate z hzM),
          by exact_mod_cast (mem_labelMembers.mp hzM).1.2⟩)
      (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm))
    have hmin : ((min V T : ℕ) : ℤ) ≤ T := by exact_mod_cast min_le_right V T
    rwa [max_eq_right (by omega)] at h
  have hsum : M.card = ∑ q ∈ L, (M.filter fun z : ℕ => (z : ZMod e) = q).card :=
    Finset.card_eq_sum_card_fiberwise fun z hz => Finset.mem_image_of_mem _ hz
  have hmin : ((min V T : ℕ) : ℤ) ≤ T := by exact_mod_cast min_le_right V T
  have hM : (e : ℤ) * M.card ≤ L.card * (T - min V T + e) := by
    rw [hsum, Nat.cast_sum, Finset.mul_sum]
    exact (Finset.sum_le_sum fun q _ => hfiber q).trans_eq (by simp)
  have hL16' : (16 : ℤ) * L.card ≤ e := by exact_mod_cast hL16
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hgap : (0 : ℤ) ≤ T - min V T + e := by omega
  have h16 : (e : ℤ) * (16 * M.card) ≤ e * (T - min V T + e) := by
    nlinarith only [hM, hL16', hgap]
  have h := le_of_mul_le_mul_left h16 he'
  have he64' : (e : ℤ) ≤ 64 := by exact_mod_cast he64
  have h' : (16 : ℤ) * M.card ≤ T - min V T + 64 := by omega
  exact_mod_cast h'

/-- **Thin tails.** The odd tails exclude the other two odds, the even tails exclude labels
`2, 6` and give the odd floors `n/2 - V`, and the fine zero tails leave at most half of label
four above `V`. The thin zero phase set also bounds the physical zero label below `V`. -/
theorem profile_le_of_eight_thin_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs₀ : 3 / 10 < s) (hs₁ : s < 1 / 2) (hus : u ≤ s)
    (hu₀ : 2 * (1 + a) / 9 ≤ u) {r q : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hq : (4 : ZMod 8) * q = 4)
    (hne : r ≠ q) (hcomp : r + q ≠ 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {T V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hgap : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + (T n + V n) ≤ n ∧ ⌊s * n⌋₊ + 2 * V n ≤ n ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n)
    (htails : ∀ᶠ n : ℕ in U, Row26.ThinTails (S n) n (T n) (V n) r q)
    (hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, V n ≤ z)
    (hthin : ∀ᶠ n : ℕ in U,
      let x := leastPositive (S n)
      x ∈ S n ∧ 0 < x ∧ 8 ∣ x ∧ V n ≤ ⌊s * n⌋₊ ∧
        x / 8 ≤ 2 * windowHoles (S n) x 8 (V n) 0) :
    8 * P s ≤ 7 * s / 2 - 1 / 2 - 2 / 9 + 5 * a / 18 := by
  have hs₀' : (0 : ℝ) ≤ s := by linarith
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊s * n⌋₊ → z ∈ S n →
      (z : ZMod 8) ∈ ({0, r, q, 4} : Finset (ZMod 8)) := by
    filter_upwards [hP.omits, hn, htails, hgap] with n hom hbn ht hg z _ hzT hzS
    rcases orderEight_fine_labels r q hr hq hne hcomp (z : ZMod 8) with hgood | hbad
    · exact hgood
    have hres : (n : ZMod 8) - ((1 : ℕ) : ZMod 8) * (z : ZMod 8) = 4 - z := by
      rw [hbn, Nat.cast_one, one_mul]
    have hsplit : (4 - (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8))) ∨
        (4 - (z : ZMod 8) = r ∨ 4 - (z : ZMod 8) = q) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hbad
    rcases hsplit with heven | hodd
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
        hom hzS (hres ▸ heven) ht.even
      omega
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w = r ∨ w = q)
        hom hzS (hres ▸ hodd) ht.odd
      omega
  have hfloor {v : ZMod 8} (hv : (4 : ZMod 8) * v = 4) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = v → n < 2 * z + 2 * V n := by
    have hc : ∀ q : ZMod 8, (4 : ZMod 8) * q = 4 → (2 : ZMod 8) * q ∈ ({2, 6} : Finset (ZMod 8)) := by
      decide +kernel
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzv
    exact lt_of_complement_tail (k := 2) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
      hom hzS (show (n : ZMod 8) - ((2 : ℕ) : ZMod 8) * (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) by
        rw [hbn, hzv, Nat.cast_ofNat, ← hv, show (4 : ZMod 8) * v - 2 * v = 2 * v by ring]
        exact hc v hv) ht.even
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs₀'))
  obtain ⟨μ₀, h₀⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (0 : ZMod 8)
  obtain ⟨μr, hMr⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' r
  obtain ⟨μq, hMq⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' q
  obtain ⟨μ₄, hM₄⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (4 : ZMod 8)
  have hmin : Tendsto (fun n => ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 (min u s)) := by
    refine (hV.min hT).congr' (Eventually.of_forall fun n => ?_)
    change min ((V n : ℝ) / n) ((⌊s * n⌋₊ : ℝ) / n) = ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (64 : ℝ)).mono_left hP.le_atTop
  have hcap₄ : 16 * μ₄ ≤ s - u := by
    have h := le_of_tendsto_of_tendsto (hM₄.const_mul 16) ((hT.sub hmin).add hε) (by
      filter_upwards [hP.omits, hn, htails, hgap, hlate] with n hom hbn ht hg hl
      have h := label_four_count hom hbn hg.2.2 ht.zero hl
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
    rw [min_eq_left hus] at h
    linarith only [h]
  have htotal := Row20.labelMass_sum_at hP h₀ hMr hMq hM₄ hsupport
  have hz : 16 * μ₀ ≤ 2 * s - u + a := by
    have h := le_of_tendsto_of_tendsto (h₀.const_mul 16)
      ((((hT.const_mul 2).sub hV).add hP.scale).add
        ((tendsto_const_div_atTop_nhds_zero_nat (16 : ℝ)).mono_left hP.le_atTop)) (by
      filter_upwards [hthin] with n hn
      obtain ⟨hx, hx₀, hdiv, hVn, hthinₙ⟩ := hn
      have h := thin_zero_count hx hx₀ hdiv hVn hthinₙ
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
    linarith
  have hR := oddMass_le_symmetric hP (by linarith) hus hr hn hV (hfloor hr) hMr
  have hQ := oddMass_le_symmetric hP (by linarith) hus hq hn hV (hfloor hq) hMq
  linarith only [htotal, hz, hR, hQ, hcap₄, hu₀]

private theorem oddPairs_fill_even (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by decide +kernel
  exact h r s hr hs hne hcomp

/-- The thin projected fibers give the odd, even and fine zero tails at the row cutoffs. -/
theorem eight_thin_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (thin : Row20.EightThinZero S n x T V r s) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hTV : T ≤ V) (hbudget : 5 * (T + V) ≤ 2 * n) (hsmall : 5 * (3 * T) ≤ 2 * n)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    Row26.ThinTails S n T V r s := by
  have hzero : Row20.EightFineZero S n := by
    rcases eight_zero_tail_split thin hx hx₀ hdiv hTV hbudget hX with htail | hfine
    · refine ⟨8, {0}, by decide, dvd_rfl, by decide, by simp, fun q hq => ?_, fun z hz hzF => ?_⟩
      · rw [Finset.mem_singleton.mp hq, ZMod.cast_zero]
      · exact htail z (by omega) (Finset.mem_singleton.mp hzF)
    · exact hfine
  refine ⟨fun z hz hq => ?_, fun z hz hq => ?_, hzero, thin.height⟩
  · rcases hq with h | h
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_r (by simpa using h) hz
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_s (by simpa using h) hz
  · obtain ⟨p, hp, q, hq', hpq⟩ := Finset.mem_add.mp (oddPairs_fill_even r s hr hs hne hcomp hq)
    have hdouble (v : ZMod 8) (hv : v ∈ ({r, s} : Finset (ZMod 8))) :
        windowHoles S x 8 V v + windowHoles S x 8 V v < x / 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h
      · simpa only [h] using thin.double_r
      · simpa only [h] using thin.double_s
    have hh : windowHoles S x 8 V p + windowHoles S x 8 V q < x / 8 := by
      have := hdouble p hp
      have := hdouble q hq'
      omega
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hh hpq.symm (by omega)

end Erdos361.Row3
