module

public import Erdos361.Certificates.Row25Missing13.CensusChecker
public import Erdos361.Certificates.Row25Missing13.WidthChecker
import Erdos361.Certificates.Row25Missing13.Width9_3
import Erdos361.Certificates.Row25Missing13.Width19_1
import Erdos361.Certificates.Row25Missing13.Width23_1
import Erdos361.Certificates.Row25Missing13.Width39_3

/-! # The row-25 missing-thirteen width cases

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- All masks that have a width split tree. -/
def widthCases : List (ℕ × ℕ × ℕ) := [
  (9, 3, 5),
  (19, 1, 34961),
  (19, 1, 66121),
  (19, 1, 163861),
  (19, 1, 393985),
  (19, 1, 491521),
  (23, 1, 82565),
  (23, 1, 287249),
  (23, 1, 304161),
  (23, 1, 559249),
  (23, 1, 6295041),
  (23, 1, 8126465),
  (39, 3, 36578796081),
  (39, 3, 77385966737),
  (39, 3, 137791318037) ]

/-- The masks listed for an order and target. -/
def widthMasks (e b : ℕ) : List ℕ := widthCases.filterMap fun (d, c, mask) =>
  cond (Nat.beq d e && Nat.beq c b) (some mask) none

/-- Each listed mask has a checked width split tree on its reduced labels. -/
theorem widthCases_sound {e b mask : ℕ} (h : (e, b, mask) ∈ widthCases) :
    ∃ (support : List ℕ) (tree : WidthTree),
      Row0Missing13.CensusKernel.maskOf support = mask ∧ support.all (Nat.blt · e) = true ∧
        tree.check e b support = true := by
  simp only [widthCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨[0, 2], widthTree9_3_5,
      by decide +kernel, by decide +kernel, widthTree9_3_5_ok⟩
  · exact ⟨[0, 4, 7, 11, 15], widthTree19_1_34961,
      by decide +kernel, by decide +kernel, widthTree19_1_34961_ok⟩
  · exact ⟨[0, 3, 6, 9, 16], widthTree19_1_66121,
      by decide +kernel, by decide +kernel, widthTree19_1_66121_ok⟩
  · exact ⟨[0, 2, 4, 15, 17], widthTree19_1_163861,
      by decide +kernel, by decide +kernel, widthTree19_1_163861_ok⟩
  · exact ⟨[0, 8, 9, 17, 18], widthTree19_1_393985,
      by decide +kernel, by decide +kernel, widthTree19_1_393985_ok⟩
  · exact ⟨[0, 15, 16, 17, 18], widthTree19_1_491521,
      by decide +kernel, by decide +kernel, widthTree19_1_491521_ok⟩
  · exact ⟨[0, 2, 7, 9, 14, 16], widthTree23_1_82565,
      by decide +kernel, by decide +kernel, widthTree23_1_82565_ok⟩
  · exact ⟨[0, 4, 9, 13, 14, 18], widthTree23_1_287249,
      by decide +kernel, by decide +kernel, widthTree23_1_287249_ok⟩
  · exact ⟨[0, 5, 10, 13, 15, 18], widthTree23_1_304161,
      by decide +kernel, by decide +kernel, widthTree23_1_304161_ok⟩
  · exact ⟨[0, 4, 7, 11, 15, 19], widthTree23_1_559249,
      by decide +kernel, by decide +kernel, widthTree23_1_559249_ok⟩
  · exact ⟨[0, 9, 10, 11, 21, 22], widthTree23_1_6295041,
      by decide +kernel, by decide +kernel, widthTree23_1_6295041_ok⟩
  · exact ⟨[0, 18, 19, 20, 21, 22], widthTree23_1_8126465,
      by decide +kernel, by decide +kernel, widthTree23_1_8126465_ok⟩
  · exact ⟨[0, 4, 5, 9, 13, 18, 22, 26, 31, 35], widthTree39_3_36578796081,
      by decide +kernel, by decide +kernel, widthTree39_3_36578796081_ok⟩
  · exact ⟨[0, 4, 7, 10, 13, 20, 23, 26, 33, 36], widthTree39_3_77385966737,
      by decide +kernel, by decide +kernel, widthTree39_3_77385966737_ok⟩
  · exact ⟨[0, 2, 4, 11, 13, 15, 24, 26, 28, 37], widthTree39_3_137791318037,
      by decide +kernel, by decide +kernel, widthTree39_3_137791318037_ok⟩

end Erdos361.Certificates.Row25Missing13
