module

public import Erdos361.UpperBound.Rows.Row25.LowerWedge
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Row 25: projected W32 words in the lower wedge

A first-period word uses the actual quotient of its entire sumset. The shorter
prefix may be repeated inside other slots whenever its integer cutoff budget
fits there.
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff addStab subFin)

namespace Erdos361.Row25

/-- The projected word in its actual quotient. The omitted residue and its
Kneser credit use the same quotient as the individual window ranks. -/
theorem lowerWedge_wordQuotient {S : AddSubmonoid ℕ} {n x h : ℕ} (T : Fin h → ℕ)
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hh : 1 ≤ h)
    (hbudget : (∑ i, T i) + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      Aperiodic (sumFinset (fun i => rowResidues S e (T i))) ∧
      (n : ZMod e) ∉ sumFinset (fun i => rowResidues S e (T i)) ∧
      (∑ i, (rowResidues S e (T i)).card) + 2 ≤ e + h ∧
      ∀ i, (rowResidues S x (T i)).card * e ≤ (rowResidues S e (T i)).card * x := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  obtain ⟨e, hex, he, hpre, haper, -, hrank, hcard⟩ :=
    Shared.kneserZModQuotient x h (fun i => rowResidues S x (T i)) hh
      (fun i => ⟨0, zero_mem_rowResidues S x (T i)⟩)
  have hcast (i : Fin h) :
      (rowResidues S x (T i)).image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e (T i) :=
    image_cast_rowResidues hex (T i)
  simp only [hcast] at hpre haper hrank hcard
  have hmiss := Shared.wordOmission S n x h T hn hxS hx hbudget
  have hmiss' : (n : ZMod e) ∉ sumFinset (fun i => rowResidues S e (T i)) := by
    intro hmem
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    simpa only [ZMod.cast_natCast hex] using hmem
  refine ⟨e, he, hex, ?_, haper, hmiss', hrank _ hmiss, hcard⟩
  intro hd
  apply hmiss'
  rw [(ZMod.natCast_eq_zero_iff n e).mpr hd]
  exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun i => zero_mem_rowResidues S e (T i), by simp⟩

/-- An even word is the double of its half word. Reflection in the omitted
target removes the one or two fixed labels from its rank credit. -/
theorem lowerWedge_halfCredit {e n h : ℕ} [NeZero e] (A : Fin h → Finset (ZMod e))
    (hh : 1 ≤ h) (hne : ∀ i, (A i).Nonempty) (hev : Even n)
    (haper : Aperiodic (sumFinset A + sumFinset A))
    (hmiss : (n : ZMod e) ∉ sumFinset A + sumFinset A) :
    2 * (∑ i, (A i).card) + 2 + (2 - e % 2) ≤ e + 2 * h := by
  have hK := Shared.sum_card_le_of_aperiodic hh A hne (Shared.Aperiodic.of_add haper)
  obtain ⟨hodd, heven⟩ := Shared.halfWordZMod e n (sumFinset A) hmiss
  rcases Nat.even_or_odd e with he | he
  · have hmod := Nat.even_iff.mp he
    have h := heven he hev
    omega
  · have hmod := Nat.odd_iff.mp he
    have h := hodd he
    omega

/-- The same integer cutoff inheritance used by the W32 rank computation. -/
theorem lowerWedge_inherit {S : AddSubmonoid ℕ} {e E T j : ℕ} (hfit : j * T ≤ E) :
    j • rowResidues S e T ⊆ rowResidues S e E :=
  (Row0Ranges.nsmul_rowResidues_subset S e T j).trans (rowResidues_mono S e hfit)

/-- A label in a shorter prefix cannot reach the target by distributing copies
among the word slots within their cutoff budgets. -/
theorem lowerWedge_repeat_ne {S : AddSubmonoid ℕ} {n e h T : ℕ} {E : Fin h → ℕ}
    (hmiss : (n : ZMod e) ∉ sumFinset (fun i => rowResidues S e (E i)))
    {r : ZMod e} (hr : r ∈ rowResidues S e T) (q : Fin h → ℕ)
    (hq : ∀ i, q i * T ≤ E i) : (∑ i, q i) • r ≠ (n : ZMod e) := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
  have hzle : z ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT)
  intro heq
  apply hmiss
  refine (mem_sumFinset_iff _ _).mpr ⟨fun i => ((q i * z : ℕ) : ZMod e), ?_, ?_⟩
  · intro i
    exact natCast_mem_rowResidues (by simpa only [smul_eq_mul] using S.nsmul_mem hzS (q i))
      ((Nat.mul_le_mul_left (q i) hzle).trans (hq i))
  · simp only [Nat.cast_mul, nsmul_eq_mul, Nat.cast_sum] at heq ⊢
    rwa [← Finset.sum_mul]

/-- Inherited repeats force the receiving support to contain the full cosets
of a smaller stabilizer quotient. This is the growth inequality used by W32. -/
theorem lowerWedge_growth {e n j : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (hzero : (0 : ZMod e) ∈ A) (hj : 1 ≤ j) (hfit : j • A ⊆ B)
    (hmiss : (n : ZMod e) ∉ B) :
    ∃ d : ℕ, 0 < d ∧ d ∣ e ∧ ¬ d ∣ n ∧
      (e / d) * (j * (((A.card * d + e - 1) / e) - 1) + 1) ≤ B.card := by
  classical
  let X := sumFinset (fun _ : Fin j => A)
  let K := addStab X
  let d := K.index
  have hd : d ∣ e := by simpa [d] using K.index_dvd_card
  have hd₀ : 0 < d := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  let _ : NeZero d := ⟨hd₀.ne'⟩
  let ψ := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  have hK : ψ.ker = K := Shared.ker_castHom_index K hd
  let W := sumFinset (fun _ : Fin j => A.image ψ)
  obtain ⟨hpre, haper, -, -, hscale⟩ := Shared.kneser_of_ker_eq ψ (ZMod.castHom_surjective hd)
    hj (fun _ : Fin j => A) (fun _ => ⟨0, hzero⟩) hK
  have hXB : X ⊆ B := by simpa [X, T2.constant_sumFinset] using hfit
  have hmissX : (n : ZMod e) ∉ X := fun hn => hmiss (hXB hn)
  have hmissD : ¬ d ∣ n := by
    intro hn
    apply hmissX
    apply (hpre _).mpr
    have hψn : ψ (n : ZMod e) = 0 := by
      change ((n : ZMod e).cast : ZMod d) = 0
      rw [ZMod.cast_natCast hd, (ZMod.natCast_eq_zero_iff n d).mpr hn]
    rw [hψn]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0,
      fun _ => Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩, by simp⟩
  have hsize := hscale ⟨0, by omega⟩
  rw [ZMod.card, ZMod.card] at hsize
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hceil : (A.card * d + e - 1) / e ≤ (A.image ψ).card := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul he).mpr ?_)
    rw [Nat.succ_mul]
    omega
  have hsum := Shared.sum_card_le_of_aperiodic hj (fun _ : Fin j => A.image ψ)
    (fun _ => (show A.Nonempty from ⟨0, hzero⟩).image ψ) haper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change j * (A.image ψ).card ≤ W.card + (j - 1) at hsum
  have hw : j * (((A.card * d + e - 1) / e) - 1) + 1 ≤ W.card := by
    have hp : 0 < (A.image ψ).card := Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩⟩
    have hm := Nat.mul_le_mul_left j (Nat.sub_le_sub_right hceil 1)
    have heq : j * ((A.image ψ).card - 1) + j = j * (A.image ψ).card := by
      rw [← Nat.mul_succ]
      exact congrArg (j * ·) (show ((A.image ψ).card - 1).succ = (A.image ψ).card by omega)
    omega
  have hXW : X.image ψ = W := OpenMathAgents.image_sumFinset ψ _
  have hfiber : ∀ b ∈ W, e / d ≤ (X.filter fun x => ψ x = b).card := by
    intro b hb
    rw [← hXW] at hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have htranslate : x +ᵥ subFin K ⊆ X.filter (fun y => ψ y = ψ x) := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_vadd_finset.mp hz
      have huK : u ∈ K := (OpenMathAgents.mem_subFin K u).mp hu
      have hψu : ψ u = 0 := AddMonoidHom.mem_ker.mp (hK.symm ▸ huK)
      apply Finset.mem_filter.mpr
      constructor
      · exact (hpre _).mpr (by simpa only [vadd_eq_add, map_add, hψu, add_zero] using (hpre _).mp hx)
      · simp only [vadd_eq_add, map_add, hψu, add_zero]
    have hcount : (x +ᵥ subFin K).card = e / d := by
      have hc : Nat.card K * d = e := by
        change Nat.card K * K.index = e
        rw [K.card_mul_index, Nat.card_zmod]
      calc
        (x +ᵥ subFin K).card = Nat.card K := by
          rw [Finset.card_vadd_finset]
          simp [subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ = e / d :=
          (Nat.mul_div_cancel (Nat.card K) hd₀).symm.trans (congrArg (fun m : ℕ => m / d) hc)
    rw [← hcount]
    exact Finset.card_le_card htranslate
  have hmaps : (X : Set (ZMod e)).MapsTo ψ W := by
    intro x hx
    rw [← hXW]
    exact Finset.mem_image_of_mem ψ hx
  have htotal : W.card * (e / d) ≤ X.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (s := W) fun b hb => hfiber b hb
  refine ⟨d, hd₀, hd, hmissD, ?_⟩
  rw [Nat.mul_comm (e / d)]
  exact (Nat.mul_le_mul_right (e / d) hw).trans (htotal.trans (Finset.card_le_card hXB))

/-- Trimming the shortest cutoff by `δ` costs at most `δ` per occurrence. -/
theorem lowerWedge_trim_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t δ : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hδ : 0 ≤ δ) (k : ℕ) :
    (k : ℝ) * windowMass P a t ≤ (k : ℝ) * windowMass P a (t - δ) + k * δ := by
  have hwin := Shared.windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)
  have hmass := hwin.2.1 (t - δ) t (by linarith)
  have h := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith only [h]

/-- The two-slot zero-fiber correction charges only the smaller multiplicity. -/
theorem lowerWedge_zeroPair_credit {x y X Y B h k : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hxy : x + y ≤ B) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    h * x + k * y ≤ h * X + k * Y - min h k * (X + Y - B) := by
  have hm : 0 ≤ min h k := le_min hh hk
  have hpair : min h k * (X + Y - B) ≤ min h k * ((X - x) + (Y - y)) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left h k) (sub_nonneg.mpr hx)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right h k) (sub_nonneg.mpr hy)
  rw [mul_add] at hpair
  nlinarith only [hpair, h₁, h₂]

/-- The W32 certificate may charge any one pair against the total weighted
zero-fiber envelope. The other zero fibers retain their own bounds. -/
theorem lowerWedge_weightedZero {ι : Type*} (I : Finset ι) {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) (h q w : ι → ℝ) {B : ℝ}
    (hh : ∀ k ∈ I, 0 ≤ h k) (hq : ∀ k ∈ I, q k ≤ w k) (hpair : q i + q j ≤ B) :
    (∑ k ∈ I, h k * q k) ≤
      (∑ k ∈ I, h k * w k) - min (h i) (h j) * (w i + w j - B) := by
  classical
  have hji : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsum (f : ι → ℝ) :
      (∑ k ∈ I, f k) = (∑ k ∈ (I.erase i).erase j, f k) + f j + f i := by
    rw [Finset.sum_erase_add _ _ hji, Finset.sum_erase_add _ _ hi]
  have hrest : (∑ k ∈ (I.erase i).erase j, h k * q k) ≤
      (∑ k ∈ (I.erase i).erase j, h k * w k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkI : k ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    exact mul_le_mul_of_nonneg_left (hq k hkI) (hh k hkI)
  have hc := lowerWedge_zeroPair_credit (hq i hi) (hq j hj) hpair (hh i hi) (hh j hj)
  rw [hsum (fun k => h k * q k), hsum (fun k => h k * w k)]
  linarith only [hrest, hc]

end Erdos361.Row25
