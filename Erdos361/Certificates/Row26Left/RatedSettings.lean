module

public import Erdos361.Certificates.MovingWidths.Checker
import Mathlib.Data.List.Sublists

/-! # Width settings for the four rated tripled gates -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths

def start : NQ := NQ.ofFrac 133 440
def finish : NQ := NQ.ofFrac 11 36

def fiberNum (num den e : ℕ) : ℕ := num * e + den - den * ((e + 1) / 3)

def height (num den e k : ℕ) : Affine :=
  let f := fiberNum num den e
  if den ≤ 2 * k * (f - den) then
    let h := NQ.ofFrac (k * (257 * den - 21 * f)) (750 * den)
    ⟨SQ.ofNQ (if k = 1 then NQ.max finish h else h), SQ.ofNat 0⟩
  else
    ⟨SQ.ofNQ (NQ.ofFrac (26 * k) 75), SQ.ofNat 0⟩

def setting (num den e : ℕ) : Setting :=
  ⟨e, [1, 2, 3].map (height num den e),
    ⟨SQ.ofNQ (NQ.ofFrac 7 250), SQ.ofNat 0⟩,
    ⟨SQ.negate (SQ.ofNQ (NQ.ofFrac 7 250)), SQ.ofNat 1⟩,
    ⟨SQ.negate (SQ.ofNQ (NQ.ofFrac e 26)), SQ.ofNQ (NQ.ofFrac (4 * e) 13)⟩⟩

/-- Combine a checked core with a checked tail of the certificate list. -/
theorem all_cons_ok {p : (ℕ × CoreCert) → Bool} {c : ℕ × CoreCert} {cs : List (ℕ × CoreCert)}
    (hc : p c = true) (hcs : cs.all p = true) : (c :: cs).all p = true := by
  simp only [List.all_cons, hc, hcs, Bool.true_and]

/-- A direct certificate covers every sublist of the eligible labels. -/
theorem direct_ok (st : Setting) (b : ℕ) (C : List ℕ) (cs : List Cell)
    (he : 0 < st.order) (hlen : 2 ≤ st.heights.length)
    (hcells : cs.all (cellOK st b C) = true) (hchain : chainOK start finish cs = true)
    (hcover : ∀ c ∈ cs, (c.caps.map Prod.fst) = eligible st.order b C ∧ c.exact = false ∧ c.row = none) :
    coreOK st start finish ⟨b, C, [cs]⟩ = true := by
  unfold coreOK
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, ?_⟩
  · exact Bool.and_eq_true_iff.mpr
      ⟨by simpa only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] using And.intro he hlen,
        by simp only [List.all_cons, List.all_nil, Bool.and_true, hcells, hchain]⟩
  apply List.all_eq_true.mpr
  intro E hE
  have hsub := (List.mem_sublists.mp (List.mem_filter.mp hE).1).subset
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨hlabels, hnot, hr⟩ := hcover c hc
  simp only [Cell.covers, hlabels, hnot, hr, Bool.not_false, Bool.true_or, Bool.and_true]
  exact List.all_eq_true.mpr fun r hr => List.contains_iff_mem.mpr (hsub hr)

end Erdos361.Certificates.Row26Left.RatedWidths
