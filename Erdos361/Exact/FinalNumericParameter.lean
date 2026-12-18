module

public import Erdos361.Exact.FinalNumericParameter000
public import Erdos361.Exact.FinalNumericParameter016
public import Erdos361.Exact.FinalNumericParameter032
public import Erdos361.Exact.FinalNumericParameter048
public import Erdos361.Exact.FinalNumericParameter064
public import Erdos361.Exact.FinalNumericParameter080
public import Erdos361.Exact.FinalNumericParameter096
public import Erdos361.Exact.FinalNumericParameter112
public import Erdos361.Exact.FinalNumericParameter128
public import Erdos361.Exact.FinalNumericParameter144

/-! # Equality cases in the parameter-four archive -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxRecDepth 4096 in
theorem parameterFour_strict : ∀ strip ∈ parameterFourArchive, strip.Strict := by
  simp only [parameterFourArchive, List.forall_mem_cons]
  exact ⟨parameterFourStrict0, parameterFourStrict1, parameterFourStrict2, parameterFourStrict3,
    parameterFourStrict4, parameterFourStrict5, parameterFourStrict6, parameterFourStrict7,
    parameterFourStrict8, parameterFourStrict9, parameterFourStrict10, parameterFourStrict11,
    parameterFourStrict12, parameterFourStrict13, parameterFourStrict14, parameterFourStrict15,
    parameterFourStrict16, parameterFourStrict17, parameterFourStrict18, parameterFourStrict19,
    parameterFourStrict20, parameterFourStrict21, parameterFourStrict22, parameterFourStrict23,
    parameterFourStrict24, parameterFourStrict25, parameterFourStrict26, parameterFourStrict27,
    parameterFourStrict28, parameterFourStrict29, parameterFourStrict30, parameterFourStrict31,
    parameterFourStrict32, parameterFourStrict33, parameterFourStrict34, parameterFourStrict35,
    parameterFourStrict36, parameterFourStrict37, parameterFourStrict38, parameterFourStrict39,
    parameterFourStrict40, parameterFourStrict41, parameterFourStrict42, parameterFourStrict43,
    parameterFourStrict44, parameterFourStrict45, parameterFourStrict46, parameterFourStrict47,
    parameterFourStrict48, parameterFourStrict49, parameterFourStrict50, parameterFourStrict51,
    parameterFourStrict52, parameterFourStrict53, parameterFourStrict54, parameterFourStrict55,
    parameterFourStrict56, parameterFourStrict57, parameterFourStrict58, parameterFourStrict59,
    parameterFourStrict60, parameterFourStrict61, parameterFourStrict62, parameterFourStrict63,
    parameterFourStrict64, parameterFourStrict65, parameterFourStrict66, parameterFourStrict67,
    parameterFourStrict68, parameterFourStrict69, parameterFourStrict70, parameterFourStrict71,
    parameterFourStrict72, parameterFourStrict73, parameterFourStrict74, parameterFourStrict75,
    parameterFourStrict76, parameterFourStrict77, parameterFourStrict78, parameterFourStrict79,
    parameterFourStrict80, parameterFourStrict81, parameterFourStrict82, parameterFourStrict83,
    parameterFourStrict84, parameterFourStrict85, parameterFourStrict86, parameterFourStrict87,
    parameterFourStrict88, parameterFourStrict89, parameterFourStrict90, parameterFourStrict91,
    parameterFourStrict92, parameterFourStrict93, parameterFourStrict94, parameterFourStrict95,
    parameterFourStrict96, parameterFourStrict97, parameterFourStrict98, parameterFourStrict99,
    parameterFourStrict100, parameterFourStrict101, parameterFourStrict102, parameterFourStrict103,
    parameterFourStrict104, parameterFourStrict105, parameterFourStrict106, parameterFourStrict107,
    parameterFourStrict108, parameterFourStrict109, parameterFourStrict110, parameterFourStrict111,
    parameterFourStrict112, parameterFourStrict113, parameterFourStrict114, parameterFourStrict115,
    parameterFourStrict116, parameterFourStrict117, parameterFourStrict118, parameterFourStrict119,
    parameterFourStrict120, parameterFourStrict121, parameterFourStrict122, parameterFourStrict123,
    parameterFourStrict124, parameterFourStrict125, parameterFourStrict126, parameterFourStrict127,
    parameterFourStrict128, parameterFourStrict129, parameterFourStrict130, parameterFourStrict131,
    parameterFourStrict132, parameterFourStrict133, parameterFourStrict134, parameterFourStrict135,
    parameterFourStrict136, parameterFourStrict137, parameterFourStrict138, parameterFourStrict139,
    parameterFourStrict140, parameterFourStrict141, parameterFourStrict142, parameterFourStrict143,
    parameterFourStrict144, parameterFourStrict145, parameterFourStrict146, parameterFourStrict147,
    parameterFourStrict148, parameterFourStrict149, parameterFourStrict150, by simp⟩

theorem parameterFour_cover_tight {strip : CheckedParameterFourStrip}
    (hst : strip ∈ parameterFourArchive) {h : ℕ} (hl : 7 ≤ h) (hu : h ≤ 12) (p w : ℝ) :
    ∃ leaf : ParameterBox, ∃ e : Evidence, leaf.Mem p w ∧
      e.okParameterFour (strip.cell.withThreshold h) leaf = true ∧
      ParameterStrict (leaf.constraints (strip.cell.withThreshold h)) e :=
  ParameterBoxTree.cover_strict (strip.checked h hl hu) (parameterFour_strict strip hst h hl hu)
    (by simp [ParameterBox.Mem, ParameterBox.unbounded])

end Erdos361.Certificates.Row24Signed
