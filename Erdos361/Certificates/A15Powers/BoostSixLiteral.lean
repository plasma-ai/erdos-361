module

public import Erdos361.Certificates.A15Powers.BoostSix
public import Erdos361.Certificates.A15Powers.Checker
import Erdos361.Certificates.A15Powers.Sound
import Mathlib.Tactic.NormNum

/-! # Width checker for the literal boost sixfold inputs -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- An ordinary floor witness or a cap obtained from a reflected receiver. -/
inductive BoostBound where
  | width (c : Choice)
  | reflected (q : NQ)

/-- The chosen width bound in the arithmetic check. -/
def boostBoundValue (g : Gate) : BoostBound → NQ
  | .width c => widthValue g c
  | .reflected q => q

/-- Check the quotient witnesses for a single row. A reflected entry is paid
for by the physical receiver inequality in the soundness theorem. -/
def boostLiteralOK (g : Gate) (core : List ℕ) (cs : List BoostBound) : Bool :=
  Nat.beq cs.length g.order &&
    ((List.range g.order).zip cs).all (fun (r, c) => match c with
      | .width w => choiceOK g core r w
      | .reflected _ => true) &&
    NQ.le (cs.foldr (fun c z => NQ.add (boostBoundValue g c) z) (NQ.ofNat 0)) g.total

/-- The labels and caps supplied by reflected receiver calculations. -/
def boostReflected (g : Gate) (cs : List BoostBound) : List (ℕ × NQ) :=
  ((List.range g.order).zip cs).filterMap fun (r, c) => match c with
    | .width _ => none
    | .reflected q => some (r, q)

private theorem boost_sum_le (g : Gate) (v : ℕ → ℝ) :
    ∀ (rs : List ℕ) (cs : List BoostBound), rs.length = cs.length →
      (∀ p ∈ rs.zip cs, v p.1 ≤ (boostBoundValue g p.2).val) →
      (rs.map v).sum ≤ (cs.foldr (fun c z => NQ.add (boostBoundValue g c) z) (NQ.ofNat 0)).val
  | [], [], _, _ => by simp [NQ.val_ofNat]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, c :: cs, h, hb => by
    have hc := hb (r, c) (by simp)
    have hcs := boost_sum_le g v rs cs (by simpa using h) (fun p hp => hb p (by simp [hp]))
    simpa [NQ.val_add, Rat.cast_add] using add_le_add hc hcs

private theorem zip_witness_unique {rs : List ℕ} {cs : List BoostBound} {r : ℕ}
    {c c' : BoostBound} (hnd : rs.Nodup) (h : (r, c) ∈ rs.zip cs)
    (h' : (r, c') ∈ rs.zip cs) : c = c' := by
  induction rs generalizing cs with
  | nil => simp at h
  | cons s rs ih =>
    cases cs with
    | nil => simp at h
    | cons v cs =>
      obtain ⟨hs, htail⟩ := List.nodup_cons.mp hnd
      simp only [List.zip_cons_cons, List.mem_cons] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact congrArg Prod.snd (h.trans h'.symm)
      · have he : r = s := congrArg Prod.fst h
        have hr : r ∈ rs := (List.of_mem_zip h').1
        exact (hs (he ▸ hr)).elim
      · have he : r = s := congrArg Prod.fst h'
        have hr : r ∈ rs := (List.of_mem_zip h).1
        exact (hs (he ▸ hr)).elim
      · exact ih htail h h'

/-- A checked literal row bounds the score after inserting the physical
receiver caps at its designated labels. -/
theorem boostLiteral_sound {g : Gate} {core : List ℕ} {cs : List BoostBound} {w v : ℕ → ℝ}
    (hc : boostLiteralOK g core cs = true) (hw : WidthRows g core w)
    (hreflection : ∀ r q, (r, q) ∈ boostReflected g cs → v r ≤ q.val)
    (hregular : ∀ r, (∀ q, (r, q) ∉ boostReflected g cs) → v r ≤ w r) :
    ((List.range g.order).map v).sum ≤ (g.total.val : ℝ) := by
  simp only [boostLiteralOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, NQ.le_iff] at hc
  have hlen : (List.range g.order).length = cs.length := by simpa using hc.1.1.symm
  have hlocal (r : ℕ) (c : BoostBound) (hr : (r, c) ∈ (List.range g.order).zip cs) :
      v r ≤ (boostBoundValue g c).val := by
    cases c with
    | reflected q =>
      apply hreflection
      exact List.mem_filterMap.mpr ⟨⟨r, .reflected q⟩, hr, rfl⟩
    | width k =>
      have hd := List.mem_range.mp (List.of_mem_zip hr).1
      have hk : choiceOK g core r k = true := hc.1.2 _ hr
      apply le_trans _ (choiceOK_sound_for hd hk hw)
      apply hregular
      intro q hq
      obtain ⟨⟨r', v'⟩, hp, heq⟩ := List.mem_filterMap.mp hq
      cases v' with
      | width _ => simp at heq
      | reflected q' =>
        have he : r' = r := congrArg Prod.fst (Option.some.inj heq)
        subst r'
        cases zip_witness_unique List.nodup_range hr hp
  exact (boost_sum_le g v _ cs hlen (fun ⟨r, c⟩ hr => hlocal r c hr)).trans (by exact_mod_cast hc.2)

end Erdos361.Certificates.A15Powers
