module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Choose

/-!
# Charging the exceptional terms at a complementary reciprocal cutoff

Fix an exceptional prefix term w. Every exceptional x starts a chain
at a multiple of the modulus, and additions of w end at n/2 - x.
A failed chain uses a missing multiple or an empty pair. A successful
chain uses the missing midpoint. Distinct starts have distinct residues
modulo w, and at most one chain can succeed.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A chosen pair of distinct summands excludes their complement. -/
private theorem terminal_complement {n a b : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (haA : a ∈ A) (hbA : b ∈ A) (hne : a ≠ b)
    (ha0 : 0 < a) (hb0 : 0 < b) (hle : a + b ≤ n / 2) : n - (a + b) ∉ A := by
  intro h
  apply ha (insert (n - (a + b)) {a, b}) (Finset.mem_powerset.mpr
    (Finset.insert_subset h (Finset.insert_subset haA (Finset.singleton_subset_iff.mpr hbA))))
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair hne]
  omega

/-- Every step after the initial site has an index in the paired range. -/
private theorem terminal_chain {n D w z j : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hw : w ∈ A) (hz : z < w) (hz0 : 0 < z) (hzA : z ∈ A)
    (hstart : D ≤ z + w) (hend : z + j * w < n / 2) :
    z + j * w ∈ A ∨ ∃ y, D ≤ y ∧ y < n / 2 ∧ y ∉ A ∧ n - y ∉ A ∧ y % w = z := by
  induction j with
  | zero => exact Or.inl (by simpa)
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hend ⊢
    rcases ih (by omega) with h | h
    · by_cases hnext : z + j * w + w ∈ A
      · exact Or.inl hnext
      have hne : z + j * w ≠ w := by
        cases j with
        | zero => simp [hz.ne]
        | succ k => rw [Nat.succ_mul]; omega
      refine Or.inr ⟨_, by omega, hend, hnext, terminal_complement ha h hw hne (by omega) (by omega) (by omega), ?_⟩
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
    · exact Or.inr h

/-- Two different prefix terms and their two terminal sites cannot all
be present, even when the midpoint is missing. -/
private theorem terminal_unique {n D x y : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hn : 2 * D ≤ n / 2) (he : 2 * (n / 2) = n)
    (hx : x ∈ A) (hy : y ∈ A) (hxD : x < D) (hyD : y < D)
    (htx : n / 2 - x ∈ A) (hty : n / 2 - y ∈ A) : x = y := by
  by_contra hne
  apply ha (insert x (insert y {n / 2 - x, n / 2 - y})) (Finset.mem_powerset.mpr
    (Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.insert_subset htx (Finset.singleton_subset_iff.mpr hty)))))
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega : n / 2 - x ≠ n / 2 - y)]
  omega

/-- If every prefix exception lies near D in its residue, the exceptions
cannot increase the optimum beyond the progression bound. -/
theorem complement_multiples_terminal {k s D n : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hs : k = 2 * s) (hD : 0 < D) (hn : n = k * D)
    (hA : A ⊆ Finset.Icc 1 (n - D)) (ha : Avoids A n)
    (hex : ∀ x ∈ A, x < D → ¬ (k + 1) ∣ x →
      x ≡ D [MOD k + 1] ∧ 4 * s * (D - x) ≤ D) :
    A.card ≤ n / 2 - D + 1 + D / (k + 1) := by
  classical
  have hs2 : 2 ≤ s := by omega
  have hn' : n = 2 * (s * D) := by rw [hn, hs, Nat.mul_assoc]
  have hhalf : s * D = n / 2 := by omega
  have hroom : 2 * D ≤ n / 2 := by rw [← hhalf]; exact Nat.mul_le_mul_right D hs2
  have he : 2 * (n / 2) = n := by omega
  let P := multiplesInInterval (D - 1) (k + 1)
  let C := A ∩ Finset.Icc 1 (D - 1)
  let E := C \ P
  let H := (Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hEA : E ⊆ A := Finset.sdiff_subset.trans Finset.inter_subset_left
  have hED {x : ℕ} (hx : x ∈ E) : 0 < x ∧ x < D := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
    omega
  have hknown {x : ℕ} (hx : x ∈ E) : (k + 1) ∣ D - x ∧ 4 * s * (D - x) ≤ D := by
    obtain ⟨hl, hu⟩ := hED hx
    have hnot : ¬ (k + 1) ∣ x := by
      intro hdiv
      apply (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_image.mpr ⟨x / (k + 1), Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hl hdiv) (by omega), Nat.div_le_div_right (by omega)⟩,
        Nat.mul_div_cancel' hdiv⟩
    obtain ⟨hmod, hsize⟩ := hex x (hEA hx) hu hnot
    exact ⟨(Nat.modEq_iff_dvd' hu.le).mp hmod, hsize⟩
  have hcount : E.card ≤ (P \ A).card + H.card := by
    by_cases h : E.Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨hw0, hwD⟩ := hED hw
      obtain ⟨hwd, hws⟩ := hknown hw
      let z (x : ℕ) := D - x + (s - 1) * (D - w)
      have hz (x : ℕ) (hx : x ∈ E) :
          0 < z x ∧ z x < w ∧ D ≤ z x + w ∧ z x + (s - 1) * w = n / 2 - x := by
        obtain ⟨hx0, hxD⟩ := hED hx
        have hxs := (hknown hx).2
        have hw' := Nat.mul_le_mul_right (D - w) (show 1 ≤ s - 1 by omega)
        have hx' := Nat.mul_le_mul_right (D - x) (show 1 ≤ s by omega)
        have hsucc : (s - 1).succ = s := by omega
        have hsm : (s - 1) * (D - w) + (D - w) = s * (D - w) := by
          rw [← Nat.succ_mul, hsucc]
        have hsplit : (s - 1) * (D - w) + (s - 1) * w + D = s * D := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hwD.le, ← Nat.succ_mul, hsucc]
        rw [Nat.mul_assoc] at hws hxs
        unfold z
        omega
      have hcharge (x : ℕ) (hx : x ∈ E) : ∃ y ∈ (P \ A) ∪ H,
          (y < n / 2 ∧ y % w = z x) ∨ (y = n / 2 ∧ n / 2 - x ∈ A) := by
        obtain ⟨hx0, hxD⟩ := hED hx
        obtain ⟨hz0, hzw, hstart, hend⟩ := hz x hx
        by_cases hzA : z x ∈ A
        · rcases terminal_chain ha (hEA hw) hzw hz0 hzA hstart (j := s - 1) (by omega) with
            ht | ⟨y, hyD, hyh, hy, hny, hmod⟩
          · rw [hend] at ht
            have hmid : n / 2 ∉ A := by
              have hf := terminal_complement ha (hEA hx) ht (by omega) hx0 (by omega) (by omega)
              rwa [show n - (x + (n / 2 - x)) = n / 2 by omega] at hf
            refine ⟨n / 2, Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hmid, ?_⟩), Or.inr ⟨rfl, ht⟩⟩
            rwa [show n - n / 2 = n / 2 by omega]
          · exact ⟨y, Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, hyh.le⟩, hy, hny⟩), Or.inl ⟨hyh, hmod⟩⟩
        · have hdiv : (k + 1) ∣ z x := dvd_add (hknown hx).1 (dvd_mul_of_dvd_right hwd _)
          have hmem : z x ∈ P := Finset.mem_image.mpr
            ⟨z x / (k + 1), Finset.mem_Icc.mpr
              ⟨Nat.div_pos (Nat.le_of_dvd hz0 hdiv) (by omega), Nat.div_le_div_right (by omega)⟩,
              Nat.mul_div_cancel' hdiv⟩
          exact ⟨z x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, hzA⟩),
            Or.inl ⟨by omega, Nat.mod_eq_of_lt hzw⟩⟩
      choose! f hf hspec using hcharge
      have hinj : (E : Set ℕ).InjOn f := by
        intro x hx y hy heq
        have hxD := (hED hx).2
        have hyD := (hED hy).2
        rcases hspec x hx with h | h <;> rcases hspec y hy with g | g
        · have heq' := h.2.symm.trans ((congrArg (· % w) heq).trans g.2)
          unfold z at heq'
          omega
        · omega
        · omega
        · exact terminal_unique ha hroom he (hEA hx) (hEA hy) hxD hyD h.2 g.2
      exact (Finset.card_le_card_of_injOn f (fun x hx => hf x hx) hinj).trans
        (Finset.card_union_le _ _)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hpair : A.card + H.card ≤ C.card + (n / 2 - (D - 1)) :=
    outer_pairs (by omega : 2 * (D - 1) + 1 ≤ n)
      (by rwa [show n - (D - 1) - 1 = n - D by omega]) ha
  have hsplit : E.card + (C ∩ P).card = C.card := Finset.card_sdiff_add_card_inter _ _
  have hsub : C ∩ P ⊆ P ∩ A :=
    fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1⟩
  have hle := Finset.card_le_card hsub
  have hPc := Finset.card_sdiff_add_card_inter P A
  have hsize : P.card ≤ D / (k + 1) := by
    unfold P
    rw [multiplesInInterval_card _ (Nat.succ_pos _)]
    exact Nat.div_le_div_right (by omega)
  omega

end Erdos361.Reciprocal
