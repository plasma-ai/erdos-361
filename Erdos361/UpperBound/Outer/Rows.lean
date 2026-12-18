module

public import Erdos361.UpperBound.SemigroupReduction
public import OpenMathAgents.Kneser
import Mathlib.Tactic.Linarith

/-! # Residue rows of a submonoid

Fix a positive member `x` of a submonoid `S` of the natural numbers. Every residue class
modulo `x` that meets `S` does so in a single progression with step `x`, starting at its least
member. The row through `Y` is the set of residues modulo `x` of the members of `S` through `Y`.
The positive members of `S` through `E` are counted exactly by the rows through `E - i x`. A
row whose `h`-fold sums stay below `n + x` cannot reach `n` modulo `x`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- The residues modulo `x` of the members of `S` through `Y`, including zero. -/
noncomputable def rowResidues (S : AddSubmonoid ℕ) (x Y : ℕ) : Finset (ZMod x) := by
  classical
  exact ((Finset.range (Y + 1)).filter (· ∈ S)).image (fun y : ℕ => (y : ZMod x))

/-- Every row contains the residue of zero. -/
theorem zero_mem_rowResidues (S : AddSubmonoid ℕ) (x Y : ℕ) : (0 : ZMod x) ∈ rowResidues S x Y := by
  classical
  exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos Y), S.zero_mem⟩, Nat.cast_zero⟩

/-- The residue of every member of `S` through `Y` lies in the row through `Y`. -/
theorem natCast_mem_rowResidues {S : AddSubmonoid ℕ} {x Y m : ℕ} (hm : m ∈ S) (hmY : m ≤ Y) :
    (m : ZMod x) ∈ rowResidues S x Y := by
  classical
  exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmY), hm⟩, rfl⟩

/-- Rows grow with their endpoint. -/
theorem rowResidues_mono (S : AddSubmonoid ℕ) (x : ℕ) {Y Z : ℕ} (hYZ : Y ≤ Z) :
    rowResidues S x Y ⊆ rowResidues S x Z := by
  classical
  apply Finset.image_subset_image
  intro y hy
  obtain ⟨hy, hyS⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := Finset.mem_range.mp hy
    omega), hyS⟩

open Classical in
/-- Members of `S` through `Y` that are not translates by `x` of smaller members have distinct
residues, and they represent the whole row. Translating the others back by `x` gives the
members through `Y - x`. -/
private theorem card_members_eq {S : AddSubmonoid ℕ} {x : ℕ} (hxS : x ∈ S) (hx : 0 < x) {Y : ℕ}
    (hY : x ≤ Y) :
    ((Finset.range (Y + 1)).filter (· ∈ S)).card =
      (rowResidues S x Y).card + ((Finset.range (Y - x + 1)).filter (· ∈ S)).card := by
  classical
  set P := (Finset.range (Y + 1)).filter (· ∈ S)
  let shifted (y : ℕ) : Prop := x ≤ y ∧ y - x ∈ S
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (p := shifted)
  have hshift : (P.filter shifted).card = ((Finset.range (Y - x + 1)).filter (· ∈ S)).card := by
    apply Finset.card_bij (fun y _ => y - x)
    · intro y hy
      obtain ⟨hyP, hle, hyS⟩ := Finset.mem_filter.mp hy
      have hyY := Finset.mem_range.mp (Finset.mem_filter.mp hyP).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hyS⟩
    · intro y hy z hz hyz
      have hy' := (Finset.mem_filter.mp hy).2.1
      have hz' := (Finset.mem_filter.mp hz).2.1
      omega
    · intro z hz
      obtain ⟨hzY, hzS⟩ := Finset.mem_filter.mp hz
      have hzY' := Finset.mem_range.mp hzY
      refine ⟨z + x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), S.add_mem hzS hxS⟩, by omega, ?_⟩, by omega⟩
      simpa using hzS
  have hfirst : ((P.filter fun y => ¬ shifted y).image fun y : ℕ => (y : ZMod x)) =
      rowResidues S x Y := by
    apply le_antisymm (Finset.image_subset_image (Finset.filter_subset _ _))
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      by_cases hs : shifted y
      · have hyP := Finset.mem_filter.mp hy
        have hprev : y - x ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hyP.1; omega), hs.2⟩
        have hcast : ((y - x : ℕ) : ZMod x) = (y : ZMod x) := by
          rw [Nat.cast_sub hs.1, ZMod.natCast_self, sub_zero]
        rw [← hcast]
        exact ih (y - x) (by omega) hprev (Finset.mem_image_of_mem _ hprev)
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hs⟩)
  have hinj : Set.InjOn (fun y : ℕ => (y : ZMod x)) (P.filter fun y => ¬ shifted y) := by
    have key (y z : ℕ) (hz : z ∈ P) (hy : ¬ shifted y) (hzy : z < y)
        (hmod : y % x = z % x) : False := by
      have hdvd : x ∣ y - z := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
      have hxle : x ≤ y - z := Nat.le_of_dvd (by omega) hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hzS := (Finset.mem_filter.mp hz).2
      have hrest : y - z - x = (q - 1) * x := by
        rw [Nat.sub_one_mul, Nat.mul_comm q x, ← hq]
      apply hy
      refine ⟨by omega, ?_⟩
      have hmem : z + (q - 1) * x ∈ S := S.add_mem hzS (by
        simpa [smul_eq_mul] using S.nsmul_mem hxS (q - 1))
      rwa [← hrest, show z + (y - z - x) = y - x by omega] at hmem
    intro y hy z hz hyz
    have hyz' := (ZMod.natCast_eq_natCast_iff' y z x).mp hyz
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    rcases lt_trichotomy y z with hlt | heq | hgt
    · exact (key z y hy'.1 hz'.2 hlt hyz'.symm).elim
    · exact heq
    · exact (key y z hz'.1 hy'.2 hgt hyz').elim
  rw [← hfirst, Finset.card_image_of_injOn hinj, ← hshift]
  omega

/-- The exact count of the positive members of `S` through `E` by rows, when `x` is the least
positive member of `S`. -/
theorem semigroupPrefixCard_eq_sum_rowResidues {S : AddSubmonoid ℕ} {x : ℕ} (hxS : x ∈ S)
    (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (E : ℕ) :
    semigroupPrefixCard S E = ∑ i ∈ Finset.range (E / x), (rowResidues S x (E - i * x)).card := by
  classical
  let members (Y : ℕ) := ((Finset.range (Y + 1)).filter (· ∈ S)).card
  have hsteps (M : ℕ) (hM : M * x ≤ E) :
      members E = ∑ i ∈ Finset.range M, (rowResidues S x (E - i * x)).card +
        members (E - M * x) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep := card_members_eq hxS hx (Y := E - M * x) (by rw [Nat.succ_mul] at hM; omega)
      rw [ih (by rw [Nat.succ_mul] at hM; omega), Finset.sum_range_succ]
      change _ + ((Finset.range (E - M * x + 1)).filter (· ∈ S)).card = _
      rw [hstep, show E - M * x - x = E - (M + 1) * x by rw [Nat.succ_mul]; omega]
      ring
  have hlast : members (E - E / x * x) = 1 := by
    have hlt : E - E / x * x < x := by
      have := Nat.mod_lt E hx
      rw [Nat.mod_eq_sub_div_mul] at this
      exact this
    rw [Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _), S.zero_mem⟩, fun y hy => ?_⟩⟩
    obtain ⟨hyY, hyS⟩ := Finset.mem_filter.mp hy
    have hyY' := Finset.mem_range.mp hyY
    by_contra hy0
    have := hmin y hyS (Nat.pos_of_ne_zero hy0)
    omega
  have hprefix : members E = semigroupPrefixCard S E + 1 := by
    have hset : (Finset.range (E + 1)).filter (· ∈ S) =
        insert 0 ((Finset.Icc 1 E).filter (· ∈ S)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨hy, hyS⟩
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr ⟨⟨by omega, by omega⟩, hyS⟩
      · rintro (rfl | ⟨⟨hy1, hyE⟩, hyS⟩)
        · exact ⟨Nat.succ_pos E, S.zero_mem⟩
        · exact ⟨by omega, hyS⟩
    change ((Finset.range (E + 1)).filter (· ∈ S)).card = _
    rw [hset, Finset.card_insert_of_notMem (by simp)]
    rfl
  have h := hsteps (E / x) (Nat.div_mul_le_self E x)
  rw [hlast, hprefix] at h
  omega

/-- A sum of `h` residues from the row through `Y`, with `h * Y < n + x`, lifts to a member of
`S` below `n + x` congruent to `n`. Padding by `x` would put `n` in `S`. -/
theorem natCast_notMem_sumFinset_rowResidues {S : AddSubmonoid ℕ} {n x Y h : ℕ} (hxS : x ∈ S)
    (hn : n ∉ S) (hY : h * Y < n + x) :
    (n : ZMod x) ∉ OpenMathAgents.sumFinset (fun _ : Fin h => rowResidues S x Y) := by
  classical
  intro hmem
  obtain ⟨f, hf, hsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hmem
  have hlift (i : Fin h) : ∃ y, (y ≤ Y ∧ y ∈ S) ∧ (y : ZMod x) = f i := by
    obtain ⟨y, hy, hyf⟩ := Finset.mem_image.mp (hf i)
    obtain ⟨hyY, hyS⟩ := Finset.mem_filter.mp hy
    exact ⟨y, ⟨by have := Finset.mem_range.mp hyY; omega, hyS⟩, hyf⟩
  choose g hg hgf using hlift
  let Z := ∑ i, g i
  have hZS : Z ∈ S := S.sum_mem fun i _ => (hg i).2
  have hZY : Z ≤ h * Y := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hg i).1
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hZn : (Z : ZMod x) = (n : ZMod x) := by
    rw [← hsum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hgf i
  have hmod := (ZMod.natCast_eq_natCast_iff' Z n x).mp hZn
  rcases le_or_gt Z n with hle | hgt
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    apply hn
    have hpad : Z + q * x ∈ S := S.add_mem hZS (by
      simpa [smul_eq_mul] using S.nsmul_mem hxS q)
    rwa [show Z + q * x = n by rw [Nat.mul_comm, ← hq]; omega] at hpad
  · have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    have := Nat.le_of_dvd (by omega) hdvd
    omega

end Erdos361
