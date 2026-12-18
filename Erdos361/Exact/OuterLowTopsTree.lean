module

public import Erdos361.Exact.OuterLowTopsSlackSound
public import Erdos361.Certificates.LowBandsDense.DoublingSound
public meta import Lean

/-!
# Rechecking the packing trees at a smaller cap

Keep the support tree and the dual rows of each piece. The kernel
checks the arithmetic again at the new numerator and denominator.
-/

open Lean Elab Tactic

namespace Erdos361.Reciprocal.OuterTree

open Certificates.LowBandsDense.Kernel

@[expose] public section

/-- Extending an increasing root keeps its positive labels in order,
including when periodic children are dropped. -/
theorem ordered_supports (d b k : ℕ) (top prune : Bool) :
    ∀ (fuel : ℕ) (L : List (List ℕ)), (∀ E ∈ L, (0 :: E).Pairwise (· < ·)) →
      ∀ E ∈ tsupports d b k top prune fuel L, (0 :: E).Pairwise (· < ·)
  | 0, _, h => h
  | fuel + 1, L, h => by
    intro E hE
    rw [tsupports, List.mem_append] at hE
    rcases hE with hE | hE
    · exact h E hE
    refine ordered_supports d b k top prune fuel _ ?_ E hE
    intro Q hQ
    obtain ⟨P, hP, hPQ⟩ := List.mem_flatMap.mp hQ
    apply OuterSlack.ordered_children (d := d) (b := b) (k := k) (top := top) (h P hP)
    cases prune
    · exact hPQ
    · exact (List.mem_filter.mp hPQ).1

theorem ordered_problems (d b k : ℕ) (top : Bool) (L : List (List ℕ))
    (h : ∀ E ∈ L, (0 :: E).Pairwise (· < ·)) :
    ∀ p ∈ lps d b k top L, (0 :: p.1).Pairwise (· < ·) := by
  intro p hp
  obtain ⟨E, hE, hp⟩ := List.mem_flatMap.mp hp
  cases ha : aperiodic d (reach d E k)
  · simp [ha] at hp
  · simp only [ha, Bool.cond_true] at hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact h E hE

theorem ordered_roots (L : List (List ℕ))
    (h : L.all (fun E => decide ((0 :: E).Pairwise (· < ·))) = true) :
    ∀ E ∈ L, (0 :: E).Pairwise (· < ·) :=
  fun E hE => of_decide_eq_true (List.all_eq_true.mp h E hE)

end

/-- Discharge the Boolean premise of a partially applied lemma. -/
private meta def checkedStep (step : Expr) : MetaM Expr := do
  let check := (← Meta.inferType step).bindingDomain!
  let proof ← Meta.mkAuxTheorem check (← Meta.mkEqRefl (mkConst ``true))
  return mkApp step proof

/-- Sortedness only needs a check on the roots of the subtree. -/
private meta def orderedTree (args : Array Expr) : MetaM Expr := do
  let L := args[8]!
  let tree := L.isAppOf ``tsupports
  let roots := if tree then L.appArg! else L
  let ordered ← checkedStep (mkApp (mkConst ``ordered_roots) roots)
  let ordered := if tree then mkAppN (mkConst ``ordered_supports) (L.getAppArgs.push ordered)
    else ordered
  return mkAppN (mkConst ``ordered_problems) (args.extract 0 4 ++ #[L, ordered])

/-- Only the cap changes. A leaf needs a fresh proof that its
Boolean check returns true with the same certificates. -/
private meta partial def tightenTree (cn cd e : Expr) : MetaM Expr := do
  if let .const name _ := e then
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "missing packing tree for {name}"
    return ← tightenTree cn cd value
  let f := e.getAppFn
  let args := e.getAppArgs
  if f.isConstOf ``passes_of_checkAll || f.isConstOf ``passes_of_checkDoubles then
    let step := mkAppN f (args.extract 0 6 ++ #[cn, cd] ++ args.extract 8 10)
    let ordered ← orderedTree args
    let lemmaName := if f.isConstOf ``passes_of_checkAll then ``OuterSlack.all_tighter
      else ``OuterSlack.doubles_tighter
    let ps := mkAppN (mkConst ``lps) (args.extract 0 4 ++ #[args[8]!])
    let bound := mkAppN (mkConst lemmaName)
      (args.extract 0 2 ++ args.extract 4 8 ++ #[cn, cd, ps, args[9]!, ordered, args[10]!])
    return mkApp step (← checkedStep bound)
  let count ←
    if f.isConstOf ``passes_tsupports_append || f.isConstOf ``passes_tsupports_children then
      pure 2
    else if f.isConstOf ``exists_check_of_passes then pure 1
    else if f.isConstOf ``passes_tsupports_nil then pure 0
    else throwError "unexpected packing tree constructor {f}"
  let split := args.size - count
  let children ← (args.extract split args.size).mapM (tightenTree cn cd)
  return mkAppN f (args.extract 0 7 ++ #[cn, cd] ++ args.extract 9 split ++ children)

elab "strict_low_tree " id:ident cn:num cd:num : tactic => withMainContext do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  closeMainGoalUsing `strict_low_tree fun _ _ =>
    tightenTree (mkNatLit cn.getNat) (mkNatLit cd.getNat) (mkConst name)

end Erdos361.Reciprocal.OuterTree
