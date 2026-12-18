module

public import Erdos361.Certificates.A15Powers.Checker
import Mathlib.Tactic.NormNum

/-! # Soundness of the pure power width checker -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- A checked width witness bounds the physical width of its residue for any input core. -/
theorem choiceOK_sound_for {g : Gate} {core : List ℕ} {r : ℕ} {c : Choice} {w : ℕ → ℝ}
    (hr : r < g.order) (hok : choiceOK g core r c = true)
    (hw : WidthRows g core w) : w r ≤ (widthValue g c).val := by
  simp only [choiceOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, List.contains_iff_mem, Nat.mul_eq] at hok
  have hFloor : Floor g core r (floorValue g c).val := by
    rcases hok.1 with h | ⟨⟨⟨⟨hh, hlim⟩, hm⟩, hmlim⟩, htail⟩
    · simpa [floorValue, h] using (Floor.scale (g := g) (core := core) (r := r))
    · have hn : c.h ≠ 0 := by omega
      simpa [floorValue, show Nat.beq c.h 0 = false from beq_eq_false_iff_ne.mpr hn] using
        (Floor.tail (g := g) (core := core) (r := r) hh hlim hm hmlim htail)
  rcases hok.2 with hk | ⟨⟨hk, hlim⟩, hmod⟩
  · simpa [widthValue, hk, NQ.val_tsub, Rat.cast_max] using hw.1 r hr _ hFloor
  · have hn : c.k ≠ 0 := by omega
    have hk' : 0 < c.k := by omega
    simp only [widthValue, show Nat.beq c.k 0 = false from beq_eq_false_iff_ne.mpr hn,
      Bool.cond_false, NQ.val_max, NQ.val_tsub, NQ.val_ofFrac _ hk', Rat.cast_max,
      Rat.cast_sub, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast, Nat.cast_one]
    simpa [max_assoc, max_left_comm, max_comm] using hw.2 r hr _ hFloor c.k hk hlim hmod

/-- A checked rank-three witness bounds the physical width of its residue. -/
theorem choiceOK_sound {g : Gate} {x y r : ℕ} {c : Choice} {w : ℕ → ℝ}
    (hr : r < g.order) (hok : choiceOK g [0, x, y] r c = true)
    (hw : WidthRows g [0, x, y] w) : w r ≤ (widthValue g c).val :=
  choiceOK_sound_for hr hok hw

/-- A list of bounds on paired entries bounds the sum of the first entries. -/
private theorem sum_map_le_widthSum (g : Gate) (w : ℕ → ℝ) :
    ∀ (rs : List ℕ) (cs : List Choice), rs.length = cs.length →
      (∀ p ∈ rs.zip cs, w p.1 ≤ (widthValue g p.2).val) →
      (rs.map w).sum ≤ (widthSum g cs).val
  | [], [], _, _ => by simp [widthSum, NQ.val_ofNat]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, c :: cs, h, hb => by
    have hc := hb (r, c) (by simp)
    have hcs := sum_map_le_widthSum g w rs cs (by simpa using h)
      (fun p hp => hb p (by simp [hp]))
    simpa [widthSum, NQ.val_add, Rat.cast_add] using add_le_add hc hcs

/-- A checked support bounds the sum of the physical widths. -/
theorem supportScore_sound {g : Gate} {core : List ℕ} {cs : List Choice} {w : ℕ → ℝ}
    (hok : supportScoreOK g core cs = true) (hw : WidthRows g core w) :
    ((List.range g.order).map w).sum ≤ (g.total.val : ℝ) := by
  simp only [supportScoreOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, NQ.le_iff] at hok
  have hr (p : ℕ × Choice) (hp : p ∈ (List.range g.order).zip cs) : p.1 < g.order := by
    exact List.mem_range.mp (List.of_mem_zip hp).1
  have hlength : (List.range g.order).length = cs.length := by
    simpa only [List.length_range] using hok.1.1.symm
  refine (sum_map_le_widthSum g w _ cs hlength ?_).trans ?_
  · exact fun p hp => choiceOK_sound_for (hr p hp) (hok.1.2 p hp) hw
  · exact_mod_cast hok.2

/-- A checked rank-three support bounds the sum of the physical widths. -/
theorem scoreOK_sound {g : Gate} {x y : ℕ} {cs : List Choice} {w : ℕ → ℝ}
    (hok : scoreOK g x y cs = true) (hw : WidthRows g [0, x, y] w) :
    ((List.range g.order).map w).sum ≤ (g.total.val : ℝ) :=
  supportScore_sound hok hw

/-- Every admissible support with checked physical widths satisfies the total cap. -/
theorem certificateOK_sound {g : Gate} {rows : List ((ℕ × ℕ) × List Choice)}
    (hc : certificateOK g rows = true) {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hy : y < g.order) (hcore : coreOK g x y = true) {w : ℕ → ℝ}
    (hw : WidthRows g [0, x, y] w) : ((List.range g.order).map w).sum ≤ (g.total.val : ℝ) := by
  simp only [certificateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  have hmem : (x, y) ∈ cores g := by
    unfold cores
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, ?_⟩
    apply List.mem_map.mpr
    refine ⟨y, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩,
      hcore⟩, rfl⟩
  rw [← hc.1] at hmem
  obtain ⟨⟨xy, cs⟩, hrow, heq⟩ := List.mem_map.mp hmem
  cases heq
  exact scoreOK_sound (hc.2 _ hrow) hw

end Erdos361.Certificates.A15Powers
