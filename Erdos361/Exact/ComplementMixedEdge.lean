module

public import Erdos361.Exact.MixedResidues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lower endpoint of the mixed progression

With few holes in both progressions, every exceptional term has
residue −n modulo k + 2 and is at least n / (k + 1) up to an
arbitrarily small linear error. Add k nearby terms to it. Any
large remaining deficit could be filled by distinct multiples.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The first H + k + 1 sites of residue −n above n / (k + 1)
supply k + 1 terms within distance X when at most H sites are missing. -/
private theorem complement_mixed_near {k n D X : ℕ} {A : Finset ℕ}
    (hn : n = k * D) (hX : (k + 1) * X ≤ D)
    (hholes : (k + 2) * ((((Finset.Ioc (n / (k + 1)) D).filter
      (fun x => (k + 2) ∣ x + n)) \ A).card + k + 1) ≤ X) :
    k + 1 ≤ (A.filter (fun x => (k + 2) ∣ x + n ∧ x ≤ n / (k + 1) + X)).card := by
  let u := n / (k + 1)
  let E := ((Finset.Ioc u D).filter (fun x => (k + 2) ∣ x + n)) \ A
  let C := A.filter (fun x => (k + 2) ∣ x + n ∧ x ≤ u + X)
  let I := Finset.Ioc u (u + (E.card + k + 1))
  let f (i : ℕ) := (k + 2) * i - n
  change (k + 2) * (E.card + k + 1) ≤ X at hholes
  have hu : (k + 1) * u ≤ n := Nat.mul_div_le _ _
  have hmax : u + X ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [Nat.mul_add, Nat.succ_mul k D]
    exact Nat.add_le_add (hu.trans hn.le) hX
  have hfi (i : ℕ) (hi : i ∈ I) : u < f i ∧ f i + n = (k + 2) * i := by
    have hlt := (Finset.mem_Ioc.mp hi).1
    have h : n < (k + 1) * i := (Nat.lt_mul_div_succ _ (Nat.succ_pos k)).trans_le
      (Nat.mul_le_mul_left _ hlt)
    unfold f
    rw [Nat.succ_mul (k + 1) i]
    omega
  have hm : Set.MapsTo f I (E ∪ C : Finset ℕ) := by
    intro i hi
    obtain ⟨hlt, heq⟩ := hfi i hi
    have hmod : (k + 2) ∣ f i + n := ⟨i, heq⟩
    have hle : f i ≤ u + X := by
      have h := Nat.mul_le_mul_left (k + 2) (Finset.mem_Ioc.mp hi).2
      rw [Nat.mul_add, Nat.succ_mul (k + 1) u] at h
      omega
    by_cases h : f i ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hmod, hle⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hlt, hle.trans hmax⟩, hmod⟩, h⟩)
  have hinj : Set.InjOn f I := by
    intro i hi j hj h
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (k + 1))
      ((hfi i hi).2.symm.trans ((congrArg (· + n) h).trans (hfi j hj).2))
  have h := (Finset.card_le_card_of_injOn f hm hinj).trans (Finset.card_union_le E C)
  unfold I at h
  rw [Nat.card_Ioc] at h
  change k + 1 ≤ C.card
  omega

/-- One exceptional term and k nearby terms hit the target residue.
If the deficit were at least X, prefix multiples could complete it. -/
private theorem complement_mixed_bound {k n D X x : ℕ} {A : Finset ℕ}
    (hn : n = k * D) (hcop : Nat.Coprime n (k + 2)) (ha : Avoids A n)
    (hD : (k + 1) * (k + 2) ≤ D)
    (hholes : (k + 2) * (2 * k * (2 * ((multiplesInInterval D (k + 2) \ A).card +
      4 * k) + 3)) ≤ X)
    (hnear : k + 1 ≤ (A.filter (fun y => (k + 2) ∣ y + n ∧ y ≤ n / (k + 1) + X)).card)
    (hx : x ∈ A) (hdiv : (k + 2) ∣ x + n) :
    n ≤ (k + 1) * x + (k + 1) * (k + 1) * X := by
  let C := A.filter (fun y => (k + 2) ∣ y + n ∧ y ≤ n / (k + 1) + X)
  change k + 1 ≤ C.card at hnear
  have hpred := Finset.pred_card_le_card_erase (s := C) (a := x)
  obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (show k ≤ (C.erase x).card by omega)
  have hBC := hB.trans (Finset.erase_subset _ _)
  have hnot : x ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
  have hmod (b : ℕ) (hb : b ∈ insert x B) : (k + 2) ∣ b + n := by
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact hdiv
    · exact (Finset.mem_filter.mp (hBC h)).2.1
  have hsub : insert x B ⊆ A \ multiplesInInterval D (k + 2) := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.insert_subset hx
      (hBC.trans (Finset.filter_subset _ _)) hb, ?_⟩
    have hbmod := hmod b hb
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    have hd := (Nat.dvd_add_right (dvd_mul_right (k + 2) i)).mp hbmod
    have := Nat.dvd_gcd hd (dvd_refl _)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at this
    omega
  have hgap : n ≤ (∑ b ∈ insert x B, b) + X := by
    by_contra! h
    have hd : 0 < k + 2 := by omega
    have hm : (k + 2) ∣ n - (∑ b ∈ insert x B, b) := by
      have hs : (k + 2) ∣ ∑ b ∈ insert x B, (b + n) := Finset.dvd_sum hmod
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.card_insert_of_notMem hnot, hc] at hs
      have ht : (k + 2) ∣ n + (k + 1) * n := by
        rw [Nat.add_comm n, ← Nat.succ_mul]
        exact dvd_mul_right _ _
      exact (Nat.ModEq.add_right_cancel' _ (hs.modEq_zero_nat.trans ht.zero_modEq_nat)).dvd'
    apply forbid_deficit_of_multiples (k := 2 * k) hd ha hsub hm _ _ (by omega)
    · rw [show 2 * (2 * k) = 4 * k by omega]
      omega
    · have hV := (Nat.le_div_iff_mul_le hd).mpr hD
      have hreach : D ≤ (k + 2) * (2 * (D / (k + 2))) := by
        refine (Nat.lt_mul_div_succ D hd).le.trans (Nat.mul_le_mul_left _ ?_)
        omega
      calc
        n ≤ k * ((k + 2) * (2 * (D / (k + 2)))) := hn.le.trans (Nat.mul_le_mul_left k hreach)
        _ = (k + 2) * (2 * k * (D / (k + 2))) := by ring
  have hsum := Finset.sum_le_sum (fun _ hb => (Finset.mem_filter.mp (hBC hb)).2.2)
  rw [Finset.sum_const, smul_eq_mul, hc] at hsum
  rw [Finset.sum_insert hnot] at hgap
  linarith only [Nat.mul_le_mul_left (k + 1) hgap, Nat.mul_le_mul_left (k + 1) hsum,
    Nat.mul_le_mul_left k (Nat.mul_div_le n (k + 1))]

/-- For any precision L, sufficiently few holes in the two progressions
force the residue and lower bound on each nonmultiple in the prefix. -/
theorem complement_mixed_edge {k : ℕ} (hk : 3 ≤ k) (L : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n D : ℕ} {A : Finset ℕ}, n = k * D → Nat.Coprime n (k + 2) →
      Avoids A n → K * ((multiplesInInterval D (k + 2) \ A).card + 1) ≤ n →
      K * ((((Finset.Ioc (n / (k + 1)) D).filter
        (fun x => (k + 2) ∣ x + n)) \ A).card + 1) ≤ n →
      ∀ x ∈ A ∩ Finset.Icc 1 D, ¬ (k + 2) ∣ x →
        (k + 2) ∣ x + n ∧ n * L ≤ L * (k + 1) * x + n := by
  let T := (k + 2) * (2 * k * (8 * k + 5))
  let c := 8 * (k + 1) * (k + 1) + 4 * (k + 1) + L * (k + 1) * (k + 1) + 1
  let K := k * c * T
  refine ⟨K, by unfold K c T; positivity, ?_⟩
  intro n D A hn hcop ha hholes hnear
  let P := A ∩ Finset.Icc 1 D
  let B := multiplesInInterval D (k + 2)
  let E := (Finset.Ioc (n / (k + 1)) D).filter (fun x => (k + 2) ∣ x + n)
  let H := max (B \ A).card (E \ A).card
  let X := T * (H + 1)
  have hP : Avoids P n := fun S hs =>
    ha S (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans Finset.inter_subset_left))
  have hh (F : Finset ℕ) (hF : F ⊆ Finset.Icc 1 D) : (F \ P).card ≤ (F \ A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxF, hxP⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxF, fun hxA => hxP (Finset.mem_inter.mpr ⟨hxA, hF hxF⟩)⟩
  have hB : (B \ P).card ≤ H :=
    (hh B (multiplesInInterval_subset _ (by omega))).trans (le_max_left _ _)
  have hE : (E \ P).card ≤ H := by
    refine (hh E ?_).trans (le_max_right _ _)
    intro x hx
    have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt this.1, this.2⟩
  have hX (q : ℕ) (hq : q ≤ c) : q * X ≤ D := by
    refine (Nat.mul_le_mul_right X hq).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    have h : K * (H + 1) ≤ n := by
      rcases le_total (B \ A).card (E \ A).card with he | he
      · unfold H; rwa [max_eq_right he]
      · unfold H; rwa [max_eq_left he]
    rwa [← hn, show k * (c * X) = K * (H + 1) by simp only [K, X, Nat.mul_assoc]]
  have hstep : k + 1 ≤ 2 * k * (8 * k + 5) :=
    (show k + 1 ≤ 2 * k by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hDX : X ≤ D := by simpa only [one_mul] using hX 1 (by unfold c; omega)
  have hD : (k + 1) * (k + 2) ≤ D := by
    rw [Nat.mul_comm]
    exact ((Nat.mul_le_mul_left _ hstep).trans (Nat.le_mul_of_pos_right T
      (Nat.succ_pos H))).trans hDX
  have hfill : (k + 2) * (2 * k * (2 * ((B \ P).card + 4 * k) + 3)) ≤ X := by
    unfold X T
    rw [Nat.mul_assoc (k + 2) _ (H + 1), Nat.mul_assoc (2 * k) _ (H + 1)]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  have hwidth : (k + 2) * ((E \ P).card + k + 1) ≤ X := by
    unfold X T
    rw [Nat.mul_assoc (k + 2) _ (H + 1)]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.mul_le_mul_right (H + 1) hstep)
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  have hclose := complement_mixed_near hn (hX (k + 1) (by unfold c; omega)) hwidth
  have hterms : k + 1 ≤ (P.filter (fun x => (k + 2) ∣ x + n ∧
      8 * (k + 1) * (k + 1) * x ≤ 8 * (k + 1) * n + D)).card := by
    refine hclose.trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hxP, hd, hle⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxP, hd, (Nat.mul_le_mul_left _ hle).trans ?_⟩
    rw [Nat.mul_add, Nat.mul_assoc _ _ (n / (k + 1))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
      (hX _ (by unfold c; omega))
  have hclass := (mixed_residues hk hn hcop (show P ⊆ Finset.Icc 1 D from
    Finset.inter_subset_right) hP hD (by
      rw [Nat.mul_assoc (4 * (k + 1))]
      exact (Nat.mul_le_mul_left _ hfill).trans (hX _ (by unfold c; omega))) hterms).1
  intro x hx hdiv
  have hmod := hclass x hx hdiv
  have hbound := complement_mixed_bound hn hcop hP hD hfill hclose hx hmod
  have hsmall := hX (L * (k + 1) * (k + 1)) (by unfold c; omega)
  have hDn : D ≤ n := hn.ge.trans' (Nat.le_mul_of_pos_left D (by omega))
  exact ⟨hmod, by linarith only [Nat.mul_le_mul_left L hbound, hsmall, hDn]⟩

end Erdos361.Reciprocal
