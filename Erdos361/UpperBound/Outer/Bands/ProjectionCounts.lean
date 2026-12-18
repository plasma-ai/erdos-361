module

public import Erdos361.UpperBound.Outer.Bands.Sampling
public import Erdos361.UpperBound.Outer.Sparse
public import Erdos361.UpperBound.Outer.Counting
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Positivity

/-! # Quotient ranks and counts in a terminal strip -/

@[expose] public section

namespace Erdos361

/-- The projected row at an index dividing the least positive member. -/
noncomputable def projectedBandRow (S : AddSubmonoid ℕ) (x Y d : ℕ) : Finset (ZMod d) := by
  classical
  exact (rowResidues S x Y).image ZMod.cast

/-- Every occupied class in a smaller row is occupied in a larger row. -/
theorem projectedBandRow_mono (S : AddSubmonoid ℕ) (x d : ℕ) {Y E : ℕ} (hYE : Y ≤ E) :
    projectedBandRow S x Y d ⊆ projectedBandRow S x E d := by
  classical
  exact Finset.image_subset_image (rowResidues_mono S x hYE)

/-- A budgeted pure word supplies a missing quotient index and its projected row rank. -/
theorem exists_pureRowRank {S : AddSubmonoid ℕ} {n x Y h : ℕ} (hn : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hh : 0 < h) (hbudget : h * Y < n + x) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
      let j := (projectedBandRow S x Y d).card
      1 ≤ j ∧ h * (j - 1) + 2 ≤ d := by
  classical
  let : NeZero x := ⟨hx.ne'⟩
  let A : Fin h → Finset (ZMod x) := fun _ => rowResidues S x Y
  have hmiss : (n : ZMod x) ∉ OpenMathAgents.sumFinset A :=
    natCast_notMem_sumFinset_rowResidues hxS hn hbudget
  have hzero (i : Fin h) : (0 : ZMod x) ∈ A i := zero_mem_rowResidues S x Y
  obtain ⟨d, hdx, hd, hpre, _, _, hrank, _⟩ :=
    Shared.kneserZModQuotient x h A hh fun i => ⟨0, hzero i⟩
  have hdn : ¬ d ∣ n := by
    intro hdn
    apply hmiss ((hpre _).mpr ?_)
    rw [ZMod.cast_natCast hdx, (ZMod.natCast_eq_zero_iff _ _).mpr hdn]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => by simpa using Finset.mem_image_of_mem ZMod.cast (hzero i), by simp⟩
  let j := (projectedBandRow S x Y d).card
  have hj : 1 ≤ j := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x Y)⟩
  have hsum := hrank _ hmiss
  simp only [A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change h * j + 2 ≤ d + h at hsum
  have hsub : h * (j - 1) + h = h * j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  exact ⟨d, hdx, hdn, hd, hj, by change h * (j - 1) + 2 ≤ d; omega⟩

/-- The quotient class count bounds a full row. -/
theorem row_card_mul_le_projectedBandRow {S : AddSubmonoid ℕ} {x Y d : ℕ} (hx : 0 < x)
    (hd : 0 < d) (hdx : d ∣ x) :
    (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x := by
  classical
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let ψ := (ZMod.castHom hdx (ZMod d)).toAddMonoidHom
  have hψ : Function.Surjective ψ := ZMod.castHom_surjective hdx
  have hcast : (ψ : ZMod x → ZMod d) = ZMod.cast := by
    funext z
    simp [ψ, ZMod.castHom_apply]
  simpa only [ZMod.card, projectedBandRow, hcast] using
    Shared.card_mul_card_le_card_image_mul ψ hψ (rowResidues S x Y)

/-- At a small missing index, sparsity halves the full-row count. -/
theorem two_mul_row_card_mul_le_projectedBandRow {S : AddSubmonoid ℕ} {n x Y E d J : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hdJ : d < J)
    (hsparse : SparsePhases S n x E J) (hYE : Y ≤ E) :
    2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x := by
  classical
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let ψ := (ZMod.castHom hdx (ZMod d)).toAddMonoidHom
  let H := ψ.ker
  let A := rowResidues S x Y
  have hsurj : Function.Surjective ψ := ZMod.castHom_surjective hdx
  have hindex : H.index = d := by
    change ψ.ker.index = d
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hsurj,
      AddSubgroup.card_top, Nat.card_zmod]
  have hmiss : (n : ZMod x) ∉ H := by
    rw [natCast_mem_iff_index_dvd, hindex]
    exact hdn
  have hfiber : ∀ b ∈ A.image ψ, 2 * (A.filter fun u => ψ u = b).card ≤ Nat.card H := by
    intro b hb
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hb
    have heq : (A.filter fun u => ψ u = ψ g) = A.filter fun u => u - g ∈ H := by
      ext u
      simp [H, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    rw [heq]
    have hhalf := hsparse H hmiss (hindex ▸ hdJ) g
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset_filter _
      (rowResidues_mono S x hYE)))).trans ?_
    convert hhalf using 2
    apply congrArg (fun s : Finset (ZMod x) => s.card)
    ext u
    simp only [Finset.mem_filter]
  have hcount := Finset.card_le_mul_card_image (f := ψ) A (Nat.card H / 2)
    (fun b hb => (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by rw [mul_comm]; exact hfiber b hb))
  have hH : Nat.card H * d = x := by rw [← hindex, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hψ : (ψ : ZMod x → ZMod d) = ZMod.cast := by
    funext z
    simp [ψ, ZMod.castHom_apply]
  rw [hψ] at hcount
  rw [Nat.mul_comm] at hcount
  change A.card ≤ (projectedBandRow S x Y d).card * (Nat.card H / 2) at hcount
  calc 2 * A.card * d ≤ 2 * ((projectedBandRow S x Y d).card * (Nat.card H / 2)) * d := by
          gcongr
    _ = (projectedBandRow S x Y d).card * (2 * (Nat.card H / 2)) * d := by ring
    _ ≤ (projectedBandRow S x Y d).card * Nat.card H * d := by
          gcongr
          simpa [mul_comm] using Nat.div_mul_le_self (Nat.card H) 2
    _ = _ := by rw [Nat.mul_assoc, hH]

/-- Projection into (j) classes bounds a set in ([a,b]) by
(j(lfloor(b-a)/dfloor+1)), with no restriction on the interval length. -/
theorem card_le_projected_interval {T : Finset ℕ} {a b d : ℕ}
    (hT : ∀ m ∈ T, a ≤ m ∧ m ≤ b) :
    T.card ≤ (T.image fun m : ℕ => (m : ZMod d)).card * ((b - a) / d + 1) := by
  classical
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image (f := fun m : ℕ => (m : ZMod d))
  intro z hz
  let F := T.filter fun m : ℕ => (m : ZMod d) = z
  have hF : F.Nonempty := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  let m₀ := F.min' hF
  have hm₀ := Finset.mem_filter.mp (F.min'_mem hF)
  have hp : ∀ m ∈ F, m₀ ≤ m ∧ m ≤ b ∧ m ≡ m₀ [MOD d] := by
    intro m hm
    obtain ⟨hmT, hmz⟩ := Finset.mem_filter.mp hm
    exact ⟨F.min'_le m hm, (hT m hmT).2,
      (ZMod.natCast_eq_natCast_iff m m₀ d).mp (hmz.trans hm₀.2.symm)⟩
  exact (card_le_div_add_one hp).trans
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_left (hT _ hm₀.1).1 _)) _)

/-- A fixed projection bounds the actual terminal mass, with at most one rounding
unit per occupied class. -/
theorem bandRowMass_last_le_projection {S : AddSubmonoid ℕ} {k n x E d : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hd : 0 < d) (hdx : d ∣ x) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    {J : ℕ} (hproj : let a := (x : ℝ) / n; let M := ⌊bandJoin k / a⌋₊
      (projectedBandRow S x (E - (M - 1) * x) d).card ≤ J) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    bandRowMass S n x E (M - 1) ≤
      (bandJoin k - M * a) * ((J : ℝ) / d) + (J : ℝ) / n := by
  classical
  intro a M
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; positivity
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hw : 0 ≤ bandJoin k - M * a :=
    sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hjoin ha.le)))
  by_cases hrow : M - 1 < E / x
  swap
  · rw [bandRowMass, ite_eq_right hrow]
    positivity
  have hM : E / x = M := by
    have h := div_le_bandJoin_floor hn hx hE
    change E / x ≤ M at h
    omega
  have hM0 : 0 < M := by omega
  let Y := E - (M - 1) * x
  have hix : (M - 1) * x ≤ E :=
    (Nat.mul_le_mul_right x (by omega)).trans (hM ▸ Nat.div_mul_le_self E x)
  have hdM : M * x = (M - 1) * x + x := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.add_mul, Nat.one_mul]
    rw [Nat.add_sub_cancel]
  have hMle : M * x ≤ E := hM ▸ Nat.div_mul_le_self E x
  have hMgt : E < (M + 1) * x := (Nat.div_lt_iff_lt_mul hx).mp (by omega)
  have hxY : x ≤ Y := by omega
  have hY2 : Y < 2 * x := by
    rw [Nat.add_mul, Nat.one_mul, hdM] at hMgt
    omega
  let T := (Finset.Icc 1 Y).filter (· ∈ S)
  have hT (m : ℕ) (hm : m ∈ T) : x ≤ m ∧ m ≤ Y := by
    obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
    exact ⟨hmin _ hmS (Finset.mem_Icc.mp hmI).1, (Finset.mem_Icc.mp hmI).2⟩
  have himage : (T.image fun m : ℕ => (m : ZMod d)) ⊆ projectedBandRow S x Y d := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    have h := Finset.mem_image_of_mem (ZMod.cast : ZMod x → ZMod d)
      (natCast_mem_rowResidues (Finset.mem_filter.mp hm).2 (hT _ hm).2)
    rwa [ZMod.cast_natCast hdx] at h
  have hcount : T.card ≤ J * ((Y - x) / d + 1) :=
    (card_le_projected_interval hT).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card himage).trans hproj))
  have hYx : ((Y - x : ℕ) : ℝ) ≤ (bandJoin k - M * a) * n := by
    have hval : Y - x = E - M * x := by omega
    have hcast : (E : ℝ) ≤ bandJoin k * n :=
      (Nat.cast_le.mpr hE).trans (Nat.floor_le (by positivity))
    rw [hval, Nat.cast_sub hMle, Nat.cast_mul]
    have han : a * n = x := div_mul_cancel₀ _ hnR.ne'
    rw [sub_mul, mul_assoc, han]
    linarith
  have hc : (T.card : ℝ) ≤ J * (((Y - x : ℕ) : ℝ) / d + 1) := by
    exact (Nat.cast_le.mpr hcount).trans (by push_cast; gcongr; exact Nat.cast_div_le)
  rw [bandRowMass, ite_eq_left hrow, rowResidues_card_eq_prefix_of_lt_twice hx hxS hmin hxY hY2,
    div_le_iff₀ hnR]
  change (T.card : ℝ) ≤ _
  refine hc.trans ?_
  calc (J : ℝ) * (((Y - x : ℕ) : ℝ) / d + 1) ≤
        J * (((bandJoin k - M * a) * n) / d + 1) := by gcongr
    _ = _ := by field_simp

end Erdos361
