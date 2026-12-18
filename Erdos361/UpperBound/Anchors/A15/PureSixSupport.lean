module

public import Erdos361.UpperBound.Anchors.A15.PureSixQuotient
public import Erdos361.Certificates.A15Powers.SixCoverage
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.Finset.Sort

/-! # Coverage of the actual pure-six quotient by the order-16 certificate -/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared Certificates.A15Powers

private theorem fixed_sixfold_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ}
    {e p rank : ℕ} [NeZero e] (hd : p ∣ e) (hd₀ : p ∣ 420)
    (hclass : ∀ᶠ n in U, 420 ∣ n)
    (hquot : ∀ᶠ n in U, ActualSixfoldQuotient (S n) n (x n) e (T n))
    (hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod e)).card = rank) :
    ∃ (b : ZMod e) (Q : Finset (ZMod e)),
      0 < b.val ∧ b.val % p = 0 ∧ (0 : ZMod e) ∈ Q ∧ Q.card = rank ∧
      b ∉ sumFinset (fun _ : Fin 6 => Q) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hact, hr, hcl⟩ := (hQ.and (hb.and (hquot.and (hrank.and hclass)))).exists
  obtain ⟨_, _, hm, _, _, _⟩ := hact
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 6 =>
    (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)) at hm
  rw [hbn, hQn] at hm
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hbnz : b ≠ 0 := by
    rintro rfl
    exact hm ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩)
  have hb₀ : 0 < b.val := Nat.pos_of_ne_zero fun h => by
    apply hbnz
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]
  have hdiv : b.val % p = 0 := by
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd]
    exact Nat.mod_eq_zero_of_dvd (hd₀.trans hcl)
  refine ⟨b, Q, hb₀, hdiv, hQ₀, hQn ▸ hr, hm, ?_⟩
  filter_upwards [hb, hQ, hquot] with n hbn hQn hact
  exact ⟨hbn, hact.2.1, hQn⟩

private theorem normalize_sixfold_support {e u b : ℕ} [NeZero e] {Q : Finset (ZMod e)}
    {target : ZMod e} (hu : IsUnit (u : ZMod e)) (hb : (u : ZMod e) * target = b)
    (hzero : (0 : ZMod e) ∈ Q) (hmiss : target ∉ sumFinset (fun _ : Fin 6 => Q)) :
    ∃ xs : List ℕ, xs.length + 1 = Q.card ∧ xs.Pairwise (· > ·) ∧
      (∀ x ∈ xs, 0 < x ∧ x < e) ∧
      (∀ j ∈ 0 :: xs, ∃ p ∈ Q, (u : ZMod e) * p = (j : ZMod e)) ∧
      ∀ core : List ℕ, core ⊆ 0 :: xs → b ∉ power e core 6 := by
  let R := Q.image (fun p => ((u : ZMod e) * p).val)
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hzero, by simp⟩
  have hRcard : R.card = Q.card := by
    rw [Finset.card_image_of_injective _ ?_]
    intro v w h
    apply hu.mul_left_cancel
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  let xs := ((R.erase 0).sort (· ≤ ·)).reverse
  have hlen : xs.length + 1 = Q.card := by
    rw [show xs.length = (R.erase 0).card by simp [xs], Finset.card_erase_of_mem hR₀, ← hRcard]
    have := Finset.card_pos.mpr ⟨0, hR₀⟩
    omega
  have hxs : xs.Pairwise (· > ·) := List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise
  have hlist : (0 :: xs).toFinset = R := by
    rw [List.toFinset_cons, show xs.toFinset = R.erase 0 by simp [xs], Finset.insert_erase hR₀]
  have hbound (j : ℕ) (hj : j ∈ xs) : 0 < j ∧ j < e := by
    have hj' : j ∈ R.erase 0 := by simpa [xs] using hj
    obtain ⟨hj₀, hjR⟩ := Finset.mem_erase.mp hj'
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hjR
    exact ⟨Nat.pos_of_ne_zero hj₀, ZMod.val_lt _⟩
  have hlift (j : ℕ) (hj : j ∈ 0 :: xs) : ∃ p ∈ Q, (u : ZMod e) * p = (j : ZMod e) := by
    have hj' : j ∈ R := hlist ▸ List.mem_toFinset.mpr hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj'
    exact ⟨p, hp, (ZMod.natCast_zmod_val _).symm⟩
  refine ⟨xs, hlen, hxs, hbound, hlift, ?_⟩
  intro core hcore hmem
  obtain ⟨p, hp, hpb⟩ := power_list_lifts (fun j hj => hlift j (hcore hj)) 6 b hmem
  have heq : p = target := hu.mul_left_cancel (hpb.trans hb.symm)
  exact hmiss (heq ▸ hp)

private theorem unit_target_cast {e b u c : ℕ} [NeZero e] {v : ZMod e}
    (hv : v.val = b) (hc : (u * b) % e = c) : (u : ZMod e) * v = (c : ZMod e) := by
  rw [← ZMod.natCast_zmod_val v, hv, ← Nat.cast_mul]
  exact (ZMod.natCast_mod (u * b) e).symm.trans (congrArg (Nat.cast : ℕ → ZMod e) hc)

/-- The actual sixfold quotient reduces to a checked order-16 input with target
eight after the order-9 and order-27 exclusions. -/
theorem exists_sixteen_sixfold_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {e : ℕ} (he : e = 9 ∨ e = 16 ∨ e = 27)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < x n)
    (hquot : ∀ᶠ n in U, ActualSixfoldQuotient (S n) n (x n) e (T n)) :
    ∃ (u : ℕ) (Q : Finset (ZMod 16)) (r s : ℕ), IsUnit (u : ZMod 16) ∧ Q.card = 3 ∧
      0 < r ∧ r < s ∧ s < 16 ∧ coreOK sixAnchor r s = true ∧
      (∀ j ∈ [0, r, s], ∃ p ∈ Q, (u : ZMod 16) * p = (j : ZMod 16)) ∧
      ∀ᶠ n : ℕ in U, (u : ZMod 16) * (n : ZMod 16) = 8 ∧ 0 < x n ∧ 16 ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 16) = Q := by
  have h420 := hclass.mono fun _ hn => hn.1
  rcases he with rfl | rfl | rfl
  · have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod 9)).card = 2 :=
      hquot.mono fun _ hn => by
        obtain ⟨_, _, _, _, _, hr⟩ := hn
        rcases hr with hr | hr | hr <;> omega
    obtain ⟨b, Q, hb₀, hdiv, hzero, hr, hmiss, -⟩ :=
      fixed_sixfold_support (by decide : 3 ∣ 9) (by decide) h420 hquot hrank
    obtain ⟨u, hu, hub⟩ := six_nine_normalize ⟨b.val, b.val_lt⟩ hb₀ hdiv
    have hv := (ZMod.isUnit_iff_coprime u.val 9).mpr hu
    obtain ⟨xs, hlen, hxs, hbound, -, hnot⟩ :=
      normalize_sixfold_support hv (unit_target_cast rfl hub) hzero hmiss
    exact (hnot _ (fun _ h => h) (six_nine_hits (by omega) hxs hbound)).elim
  · have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod 16)).card = 3 :=
      hquot.mono fun _ hn => by
        obtain ⟨_, _, _, _, _, hr⟩ := hn
        rcases hr with hr | hr | hr <;> omega
    obtain ⟨b, Q, hb₀, hdiv, hzero, hr, hmiss, hfixed⟩ :=
      fixed_sixfold_support (by decide : 4 ∣ 16) (by decide) h420 hquot hrank
    obtain ⟨u, hu, h₄ | h₈⟩ := six_sixteen_normalize ⟨b.val, b.val_lt⟩ hb₀ hdiv
    · have hv := (ZMod.isUnit_iff_coprime u.val 16).mpr hu
      obtain ⟨xs, hlen, hxs, hbound, -, hnot⟩ :=
        normalize_sixfold_support hv (unit_target_cast rfl h₄) hzero hmiss
      exact (hnot _ (fun _ h => h) (six_sixteen_hits_four (by omega) hxs hbound)).elim
    · have hv := (ZMod.isUnit_iff_coprime u.val 16).mpr hu
      have hb₈ : (u.val : ZMod 16) * b = (8 : ℕ) := unit_target_cast rfl h₈
      obtain ⟨xs, hlen, hxs, hbound, hlabels, hnot⟩ :=
        normalize_sixfold_support hv hb₈ hzero hmiss
      obtain ⟨s, r, rfl⟩ := List.length_eq_two.mp (show xs.length = 2 by omega)
      have hsr : r < s := (List.pairwise_cons.mp hxs).1 r (by simp)
      have hr₀ := (hbound r (by simp)).1
      have hs₁ := (hbound s (by simp)).2
      have hsub : ([0, r, s] : List ℕ) ⊆ [0, s, r] := by
        intro j hj
        simpa only [List.mem_cons, List.not_mem_nil, or_false, or_comm, or_left_comm] using hj
      have hc := sixAnchor_core ⟨r, hsr.trans hs₁⟩ ⟨s, hs₁⟩ hr₀ hsr (hnot _ hsub)
      refine ⟨u.val, Q, r, s, hv, hr, hr₀, hsr, hs₁, hc, fun j hj => hlabels j (hsub hj), ?_⟩
      filter_upwards [hfixed, hclass] with n hn hcl
      exact ⟨by simpa only [hn.1, Nat.cast_ofNat] using hb₈, hcl.2, hn.2⟩
  · have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod 27)).card = 5 :=
      hquot.mono fun _ hn => by
        obtain ⟨_, _, _, _, _, hr⟩ := hn
        rcases hr with hr | hr | hr <;> omega
    obtain ⟨b, Q, hb₀, hdiv, hzero, hr, hmiss, -⟩ :=
      fixed_sixfold_support (by decide : 3 ∣ 27) (by decide) h420 hquot hrank
    obtain ⟨u, hu, h₃ | h₉⟩ := six_twentySeven_normalize ⟨b.val, b.val_lt⟩ hb₀ hdiv
    · have hv := (ZMod.isUnit_iff_coprime u.val 27).mpr hu
      obtain ⟨xs, hlen, hxs, hbound, -, hnot⟩ :=
        normalize_sixfold_support hv (unit_target_cast rfl h₃) hzero hmiss
      exact (hnot _ (fun _ h => h) (six_twentySeven_hits (by omega) hxs hbound (Or.inl rfl))).elim
    · have hv := (ZMod.isUnit_iff_coprime u.val 27).mpr hu
      obtain ⟨xs, hlen, hxs, hbound, -, hnot⟩ :=
        normalize_sixfold_support hv (unit_target_cast rfl h₉) hzero hmiss
      exact (hnot _ (fun _ h => h) (six_twentySeven_hits (by omega) hxs hbound (Or.inr rfl))).elim

end Erdos361.A15
