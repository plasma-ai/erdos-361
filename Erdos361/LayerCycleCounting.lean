module
public import Erdos361.LayerAssignments
public import Erdos361.LayeredGraph
public import Erdos361.RegularCycleCounting

public section
namespace Erdos361

private def successorEdges (k : ℕ) [NeZero k] : Finset (Fin k × Fin k) :=
  Finset.univ.image fun i => (i, i + 1)

private theorem successorEdges_card (k : ℕ) [NeZero k] : (successorEdges k).card = k := by
  rw [successorEdges, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

private theorem successorEdges_loopless {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {e : Fin k × Fin k} (he : e ∈ successorEdges k) : e.1 ≠ e.2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (next_layer_ne hk i).symm

private theorem successorEdges_asymm {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {e : Fin k × Fin k} (he : e ∈ successorEdges k) : e.swap ∉ successorEdges k := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  intro hrev
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hrev
  have hfirst : j = i + 1 := congrArg Prod.fst hj
  have hnext : j + 1 = i := congrArg Prod.snd hj
  exact second_layer_ne hk i (hfirst ▸ hnext)

/-- Dense regular pairs around a directed cycle give many cycles in the original
layers whenever each cell contains a positive fraction of its prescribed layer. -/
theorem layeredCycles_regular_lower {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (edges : Fin k → Finset (V × V))
    (G : SimpleGraph (Fin k × V)) [DecidableRel G.Adj]
    (S U : Fin k → Finset (Fin k × V)) {d τ ε : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hnext : ∀ i x y, G.Adj (i, x) (i + 1, y) → (x, y) ∈ edges i)
    (hUS : ∀ i, U i ⊆ S i) (hlayer : ∀ i, ∀ v ∈ U i, v.1 = i)
    (hsize : ∀ i, τ * (S i).card ≤ (U i).card)
    (hreg : ∀ i, G.IsUniform ε (S i) (S (i + 1)))
    (hdense : ∀ i, d ≤ (G.edgeDensity (S i) (S (i + 1)) : ℝ)) :
    (d ^ k * τ ^ k - (k : ℝ) * ε) * (∏ i, ((S i).card : ℝ)) ≤
      ((layeredCycles edges).card : ℝ) := by
  classical
  let E := successorEdges k
  have hregular (e) (he : e ∈ E) : G.IsUniform ε (S e.1) (S e.2) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hreg i
  have hdensity (e) (he : e ∈ E) : d ≤ (G.edgeDensity (S e.1) (S e.2) : ℝ) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hdense i
  have hcount := regular_pattern_count_lower G S U E hd hd1 hτ hε hUS hsize
    (fun _ he => successorEdges_loopless hk he) (fun _ he => successorEdges_asymm hk he)
    hregular hdensity
  have hvalid (f) (hf : f ∈ patternAssignments G U E) :
      (∀ i, f i ∈ U i) ∧ ∀ e ∈ E, G.Adj (f e.1) (f e.2) := by
    simpa only [patternAssignments, Finset.mem_filter, Finset.mem_univ, true_and] using hf
  have hprojection := card_le_layeredCycles_of_assignments edges G (patternAssignments G U E)
    hnext (fun f hf i => hlayer i (f i) ((hvalid f hf).1 i))
    (fun f hf i => (hvalid f hf).2 (i, i + 1)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  simpa only [E, successorEdges_card, Fintype.card_fin] using hcount.trans (Nat.cast_le.mpr hprojection)

end Erdos361
