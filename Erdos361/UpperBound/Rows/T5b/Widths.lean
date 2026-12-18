module

public import Erdos361.Certificates.MovingWidths.Sound
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Label widths of a tripled core at a moving cutoff

The physical inequalities behind the width certificates of
`Erdos361.Certificates.MovingWidths`, at any cutoff `s`: packing above the first heights, the
floors and word rows from the tails of `k • C` at heights `H_k(s)`, the symmetric window of a
pure arity and the zero-receiver row (`A15.word_width_le_of_tail`, `A15.width_le_symmetric`,
`A15.zero_receiver_word_width`). A checked core certificate then bounds the profile:
`e P(s) ≤ bench(s)` (`profile_le_of_core`). Rows 21 and 26 share this.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.T5b

open Shared A15 T6 Certificates Certificates.MovingWidths

/-- The core residues in the quotient. -/
def coreSet (e : ℕ) (C : List ℕ) : Finset (ZMod e) := C.toFinset.image (Nat.cast : ℕ → ZMod e)

/-- The completing residue in the quotient. -/
theorem cast_comp {e : ℕ} (he : 0 < e) (b x : ℕ) :
    ((comp e b x : ℕ) : ZMod e) = (b : ZMod e) - x := by
  have hx : x % e ≤ b + e := (Nat.mod_lt x he).le.trans (Nat.le_add_left e b)
  rw [comp, ZMod.natCast_mod, Nat.cast_sub hx, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]
  ring

/-- A residue found by `inMultiple` is a sum of `k` core residues. -/
theorem mem_sumFinset_of_inMultiple {e : ℕ} (he : 0 < e) {C : List ℕ} :
    ∀ (k r : ℕ), inMultiple e C k r = true →
      (r : ZMod e) ∈ sumFinset (fun _ : Fin k => coreSet e C)
  | 0, r, h => by
    have hr : r % e = 0 := by simpa [inMultiple] using h
    change (r : ZMod e) ∈ ({0} : Finset (ZMod e))
    rw [Finset.mem_singleton, ← ZMod.natCast_mod, hr, Nat.cast_zero]
  | k + 1, r, h => by
    obtain ⟨c, hc, hk⟩ := List.any_eq_true.mp h
    have ih := mem_sumFinset_of_inMultiple he k _ hk
    change (r : ZMod e) ∈ sumFinset (fun _ : Fin k => coreSet e C) + coreSet e C
    refine Finset.mem_add.mpr ⟨_, ih, c, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hc), ?_⟩
    have hle : c % e ≤ r + e := (Nat.mod_lt c he).le.trans (Nat.le_add_left e r)
    rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]
    ring

/-- A sum over the positions of a word is the sum over its letters. -/
private theorem word_get_sum {β : Type*} [AddCommMonoid β] (word : List ℕ) (f : ℕ → β) :
    (∑ i : Fin word.length, f word[(i : ℕ)]) = (word.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

/-- **The width facts of a dense label decomposition.** Given tails of `k • C` from the
heights `H_k(s)`, a floor below the minimum scale and a zero cap above `s - min a s`, the label
masses and first heights at the cutoff `s` satisfy every inequality the width certificates use. -/
theorem widthFacts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {u b : ℕ} {C : List ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a s st.order u E) (hP : StandingProfile U S P a)
    (he : 0 < st.order) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = b) (hC₀ : 0 ∈ C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hlen : 1 ≤ st.heights.length)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order C),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s) :
    Facts st b C s E D.mass D.height where
  nonneg := D.mass_nonneg
  zero := D.zero_mass.trans hzero
  floor r hr := hfloor.trans (first_height_ge_minimum D hP hr)
  packing := D.packing
  tail w hw k hk hkl hin := by
    have h := first_word_ge_of_tail D hP hu (hH k hk hkl)
      (htail k hk hkl _ (mem_sumFinset_of_inMultiple he k _ hin)) hb (fun i : Fin w.length => w[(i : ℕ)])
      (fun i => hw _ (List.getElem_mem _)) (by
        rw [word_get_sum w (fun r => (r : ZMod st.order)), cast_comp he, ← Nat.cast_list_sum]
        ring)
    rwa [word_get_sum w D.height] at h
  symmetric r hr h hh hhit v hv := by
    have hhit' : (h : ZMod st.order) * r = b := by
      have hc := congrArg (fun n : ℕ => (n : ZMod st.order)) hhit
      simpa only [ZMod.natCast_mod, Nat.cast_mul] using hc
    exact width_le_symmetric D hP hs he hh hu hb hr hv hhit'
  receiver w hw hwE hsum := by
    have h0 : (0 : ZMod st.order) ∈ sumFinset (fun _ : Fin 1 => coreSet st.order C) := by
      change (0 : ZMod st.order) ∈ ({0} : Finset (ZMod st.order)) + coreSet st.order C
      exact Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0, 0,
        Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr hC₀, Nat.cast_zero⟩, zero_add 0⟩
    have h := zero_receiver_word_width D hP hu hs hs' hsH (htail 1 le_rfl hlen 0 h0) hb
      (fun i : Fin w.length => w[(i : ℕ)]) (fun i => hwE _ (List.getElem_mem _)) (by
        rw [word_get_sum w (fun r => (r : ZMod st.order)), ← Nat.cast_list_sum]
        have hc := congrArg (fun n : ℕ => (n : ZMod st.order)) hsum
        simpa only [ZMod.natCast_mod] using hc)
    rwa [word_get_sum w D.mass] at h

/-- **A checked core bounds the profile.** At a cutoff `s` of a checked core certificate on
`[start, finish]` with `s ≤ H_1(s)`, `s + H_2(s) < 1` and `2 s + H_1(s) < 1`, if the tails of
`k • C` start at `H_k(s)` in the class `u n = b`, the floor is at most the minimum scale and the
zero cap is at least `s - min a s`, then `e P(s)` is at most the benchmark. -/
theorem profile_le_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {start finish : NQ} {K : CoreCert} {u : ℕ} (hP : StandingProfile U S P a)
    (hK : coreOK st start finish K = true) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = K.target)
    (hC₀ : 0 ∈ K.support) (hs0 : (start.val : ℝ) ≤ s) (hs1 : s ≤ finish.val) (hs : 0 ≤ s)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order K.support),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s) :
    st.order * P s ≤ st.bench.val s := by
  have hK' := hK
  simp only [coreOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hK'
  obtain ⟨⟨⟨he, hlen⟩, -⟩, -⟩ := hK'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs he hu
  have hf := widthFacts D hP he hu hb hC₀ hs (by linarith) (by omega) hH hsH htail hfloor hzero
  have hsum := core_sound hK hs0 hs1 h2 h1
    (fun r hr => Finset.mem_Ioo.mp (hE hr)) hf
  have h0 : 0 ∉ E := fun h => (lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1)
  rw [D.total, Finset.sum_insert h0]
  exact hsum

end Erdos361.T5b
