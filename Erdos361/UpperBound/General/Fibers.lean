module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Window

/-! # Half-full fibers of a period -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- Two fibers of combined size greater than one label period fill the sum label above the sum
of their cutoffs minus one period. -/
theorem mem_of_halfFull_windowFibers {S : AddSubmonoid ℕ} {x e T₁ T₂ z : ℕ}
    {α β : ZMod e} (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e) (hex : e ∣ x)
    (hcard : x / e < (windowFiber S x e T₁ α).card + (windowFiber S x e T₂ β).card)
    (hlabel : (z : ZMod e) = α + β) (hbudget : T₁ + T₂ < z + x) : z ∈ S := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let _ : NeZero e := ⟨he.ne'⟩
  let π := ZMod.castHom hex (ZMod e)
  let F₁ := windowFiber S x e T₁ α
  let F₂ := windowFiber S x e T₂ β
  let A := F₁.image (fun a : ℕ => (a : ZMod x))
  let B := F₂.image (fun b : ℕ => (z : ZMod x) - b)
  have hinj {T : ℕ} {c : ZMod e} :
      Set.InjOn (fun a : ℕ => (a : ZMod x)) (windowFiber S x e T c) := by
    intro a ha b hb hab
    exact Shared.eq_of_mem_lastWindow ((Finset.mem_filter.mp ha).1)
      ((Finset.mem_filter.mp hb).1) hab
  have hA : A.card = F₁.card := Finset.card_image_of_injOn hinj
  have hB : B.card = F₂.card := by
    exact Finset.card_image_of_injOn (fun _ ha _ hb hab => hinj ha hb (sub_right_injective hab))
  have hπ : (A ∪ B).image π ⊆ {α} := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_singleton]
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      rw [map_natCast]
      exact (Finset.mem_filter.mp ha).2.1
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      rw [map_sub, map_natCast, map_natCast, hlabel, (Finset.mem_filter.mp hb).2.1]
      exact add_sub_cancel_right α β
  have hsize := Shared.card_mul_card_le_card_image_mul π.toAddMonoidHom
    (ZMod.castHom_surjective hex) (A ∪ B)
  simp only [ZMod.card] at hsize
  have hsize' : (A ∪ B).card ≤ x / e := by
    apply (Nat.le_div_iff_mul_le he).mpr
    apply hsize.trans
    have h := Finset.card_le_card hπ
    rw [Finset.card_singleton] at h
    simpa using Nat.mul_le_mul_right x h
  have hmeet : ¬ Disjoint A B := by
    intro hsep
    rw [Finset.card_union_of_disjoint hsep, hA, hB] at hsize'
    exact (not_lt_of_ge hsize') hcard
  obtain ⟨q, hqA, hqB⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨a, ha, ha'q⟩ := Finset.mem_image.mp hqA
  obtain ⟨b, hb, hb'q⟩ := Finset.mem_image.mp hqB
  obtain ⟨haT, -, haS⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, -, hbS⟩ := Finset.mem_filter.mp hb
  have hab : ((a + b : ℕ) : ZMod x) = z := by
    rw [Nat.cast_add, ha'q, ← hb'q, sub_add_cancel]
  have hle : a + b ≤ z := by
    by_contra! h
    have hdvd := Nat.dvd_of_mod_eq_zero
      (Nat.sub_mod_eq_zero_of_mod_eq ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hab))
    have hperiod := Nat.le_of_dvd (by omega : 0 < a + b - z) hdvd
    have ha' := (Shared.mem_lastWindow.mp haT).1
    have hb' := (Shared.mem_lastWindow.mp hbT).1
    omega
  exact Shared.padding S x (a + b) z hxS (S.add_mem haS hbS) hle hab.symm

/-- The doubled label of a half-full fiber is complete above twice its cutoff
minus one period. -/
theorem mem_of_halfFull_windowFiber {S : AddSubmonoid ℕ} {x e T z : ℕ}
    {α : ZMod e} (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e) (hex : e ∣ x)
    (hcard : x / e < 2 * (windowFiber S x e T α).card)
    (hlabel : (z : ZMod e) = α + α) (hbudget : T + T < z + x) : z ∈ S :=
  mem_of_halfFull_windowFibers hxS hx he hex (by simpa [two_mul] using hcard) hlabel hbudget

/-- **Finite budget.** If three half-full fibers at one cutoff hit the target label, their
cutoff budget must reach the target plus the period. -/
theorem target_add_period_le_of_halfFull_triple {S : AddSubmonoid ℕ} {n x e T : ℕ}
    (V : Finset (ZMod e)) (hnS : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e)
    (hex : e ∣ x) (hTn : T ≤ n) (hhit : (n : ZMod e) ∈ V + V + V)
    (hfiber : ∀ c ∈ V, x / e < 2 * (windowFiber S x e T c).card) : n + x ≤ 3 * T := by
  classical
  obtain ⟨r, hr, c, hc, hsum⟩ := Finset.mem_add.mp hhit
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hr
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (windowFiber S x e T c).card by
    have := (Nat.zero_le (x / e)).trans_lt (hfiber c hc)
    omega)
  obtain ⟨hgT, hgc, hgS⟩ := Finset.mem_filter.mp hg
  have hgle := (Shared.mem_lastWindow.mp hgT).1
  by_contra! hbudget
  have hg_le_n : g ≤ n := hgle.trans hTn
  have hlabel : ((n - g : ℕ) : ZMod e) = α + β := by
    rw [Nat.cast_sub hg_le_n, hgc, ← hsum, add_sub_cancel_right]
  have hpair : x / e < (windowFiber S x e T α).card + (windowFiber S x e T β).card := by
    have := hfiber α hα
    have := hfiber β hβ
    omega
  have hmem := mem_of_halfFull_windowFibers hxS hx he hex hpair hlabel
    (show T + T < n - g + x by omega)
  exact hnS (by simpa [Nat.sub_add_cancel hg_le_n] using S.add_mem hmem hgS)

end Erdos361
