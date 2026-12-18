module

public import Erdos361.Exact.FifthRiseData
public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.ElevenExtendWord
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Projection bounds on the rise to two fifths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- A terminal interval supplies a term congruent to the target.
Its complement would belong to any fixed tail of multiples above one half. -/
theorem fifth_rise_no_tail (D : FifthRiseData U S P a r s) {e : ℕ} [NeZero e] :
    ¬ LabelTail U S e 0 (1 / 2) := by
  intro htail
  have hgap : s - r - P s + P r < (s - r) / e := by
    have h := div_pos (sub_pos.mpr D.hu) (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e)
    linarith only [D.hfull, D.hm, h]
  obtain ⟨z, ζ, hz, hζ, -, hζs⟩ := exists_shell_residue D.hP
    (tendsto_floor_mul_div D.hP.le_atTop (by linarith [D.hl] : 0 ≤ r))
    (tendsto_floor_mul_div D.hP.le_atTop (by linarith [D.hl, D.hu] : 0 ≤ s)) D.hu
    (fun n => (n : ZMod e)) hgap
  have ht := hζ.eventually (gt_mem_nhds (hζs.trans_lt D.hs))
  have hpos : ∀ᶠ n in U, 0 < n := D.hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hns, ⟨hzS, hze⟩, hz', hmem⟩ :=
    (hpos.and (D.hP.omits.and
      (hz.and (ht.and (htail (1 / 10) (by norm_num)))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle := (div_lt_iff₀ hn').mp hz'
  have hzn : z n ≤ n := Nat.cast_le.mp (show (z n : ℝ) ≤ n by linarith)
  have hsub : n - z n ∈ S n := hmem _ (by rw [Nat.cast_sub hzn, hze, sub_self])
    (by rw [Nat.cast_sub hzn]; linarith)
  exact hns (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hsub hzS)

/-- Strict excess in a doubled pair would give a fixed tail of multiples. -/
theorem fifth_rise_pair (D : FifthRiseData U S P a r s) : WindowPairCap P a := by
  intro u v hu hv hb
  by_contra! h
  have h2 := D.hS.mono fun _ hn => (by decide : 2 ∣ 420).trans hn.1
  have hx := leastPositive_actualPeriod D.hP D.ha
  obtain ⟨e, _, C, θ, ⟨k, hk⟩, _, _, hzero, _, _, hθ, _, hmem⟩ :=
    Shared.pairSaturation U S P a _ a u v _ D.hP h2 hx hu hv hb (by linarith) (sub_pos.mpr h)
  have : NeZero e := ⟨by omega⟩
  apply fifth_rise_no_tail (e := e) D
  apply labelTail_of_error D.hP.le_atTop hθ
  filter_upwards [hmem] with n hn
  intro z hz hZ
  exact hn z (hz ▸ hzero) (by
    linarith only [hZ, mul_nonneg D.ha.le (Nat.cast_nonneg (α := ℝ) n)])

/-- The cost of trimming the pair to the doubled budget is at most the excess. -/
theorem fifth_rise_projection_pair (D : FifthRiseData U S P a r s)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hLip := (Shared.windowMassBounds U S P _ a D.hP.toIsProfile hx).2.1
  exact Row6.pairTrimAt D.ha.le (fifth_rise_pair D) hLip u v hu hv

/-- A projected word containing the interior cutoff reaches the full
period bound whenever its endpoints fit the budget. -/
theorem fifth_rise_word (D : FifthRiseData U S P a r s)
    (t : List ℝ) (ht : ∀ u ∈ t, 0 ≤ u) (hb : r + t.sum ≤ 1 + a) :
    windowMass P a r + (t.map (windowMass P a)).sum ≤ a := by
  have hx := leastPositive_actualPeriod D.hP D.ha
  cases t with
  | nil =>
    rw [List.map_nil, List.sum_nil, add_zero]
    exact ((Shared.windowMassBounds U S P _ a D.hP.toIsProfile hx).2.2 r).2
  | cons z zs =>
    obtain ⟨c, hc, hcr, hm⟩ := D.hleft
    let w := r :: z :: zs
    have hnonneg : ∀ i, 0 ≤ w.get i := by
      intro i
      rcases List.mem_cons.mp (List.get_mem w i) with h | h
      · rw [h]
        linarith
      · exact ht _ h
    have hsum : ∑ i, w.get i ≤ 1 + a := by
      rw [← List.sum_ofFn, List.ofFn_get]
      exact hb
    have hh : 2 ≤ w.length := by simp [w]
    have h := eleven_projection_word D.hP (D.hS.mono fun _ hn => hn.1) hx
      (by linarith) hcr (by linarith only [D.hm, hm]) hh w.get
      ⟨0, by omega⟩ rfl hnonneg hsum
    rw [← List.sum_ofFn] at h
    change (List.ofFn (windowMass P a ∘ w.get)).sum ≤ a at h
    rw [← List.map_ofFn, List.ofFn_get] at h
    exact h

/-- The three-slot projection at the interior cutoff. -/
theorem fifth_rise_triple (D : FifthRiseData U S P a r s) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : r + u + v ≤ 1 + a) :
    windowMass P a r + windowMass P a u + windowMass P a v ≤ a := by
  have h := fifth_rise_word D [u, v] (by simp [hu, hv]) (by simpa [add_assoc] using hb)
  simpa [add_assoc] using h

/-- Three copies of a donor window together with the interior cutoff. -/
theorem fifth_rise_four (D : FifthRiseData U S P a r s) {t : ℝ}
    (ht : 0 ≤ t) (hb : r + 3 * t ≤ 1 + a) :
    windowMass P a r + 3 * windowMass P a t ≤ a := by
  have h := fifth_rise_word D [t, t, t] (by simp [ht]) (by simp; linarith)
  simp at h
  linarith

/-- Scale the endpoints after the first slot to fit the remaining
budget. Their total loss is bounded by the total distance trimmed. -/
theorem fifth_rise_projection_word (D : FifthRiseData U S P a r s)
    (t : List ℝ) (ht : ∀ u ∈ t, 0 ≤ u) :
    windowMass P a r + (t.map (windowMass P a)).sum ≤ a + max 0 (r + t.sum - 1 - a) := by
  rcases le_or_gt (r + t.sum) (1 + a) with hb | hb
  · exact (fifth_rise_word D t ht hb).trans (le_add_of_nonneg_right (le_max_left _ _))
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hLip := (Shared.windowMassBounds U S P _ a D.hP.toIsProfile hx).2.1
  have hB : 0 ≤ 1 + a - r := by linarith only [D.ha, D.hr]
  have ht' : 0 < t.sum := by linarith
  let c := (1 + a - r) / t.sum
  have hc : 0 ≤ c := div_nonneg hB ht'.le
  have hc' : c ≤ 1 := (div_le_one ht').mpr (by linarith)
  let f (u : ℝ) := c * u
  have hf : ∀ v ∈ t.map f, 0 ≤ v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact mul_nonneg hc (ht _ hu)
  have heq : (t.map f).sum = 1 + a - r := by
    have hmul (l : List ℝ) : (l.map f).sum = c * l.sum := by
      induction l with
      | nil => simp
      | cons u l ih => simp only [List.map_cons, List.sum_cons, ih, f, mul_add]
    rw [hmul]
    exact div_mul_cancel₀ _ ht'.ne'
  have hcost (l : List ℝ) (hl : ∀ u ∈ l, 0 ≤ u) :
      (l.map (windowMass P a)).sum - ((l.map f).map (windowMass P a)).sum ≤
        l.sum - (l.map f).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have hu := hl u List.mem_cons_self
      have hle : f u ≤ u := mul_le_of_le_one_left hu hc'
      simp only [List.map_cons, List.sum_cons]
      linarith only [hLip _ _ hle, ih (fun v hv => hl _ (List.mem_cons_of_mem u hv))]
  have h := fifth_rise_word D _ hf (by rw [heq]; linarith)
  rw [max_eq_right (by linarith)]
  linarith only [h, hcost t ht, heq]

end Erdos361.Reciprocal
