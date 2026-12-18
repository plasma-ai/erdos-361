module

public import Erdos361.Certificates.Row0Missing13.CensusChecker
public import Erdos361.Certificates.Row0Missing13.WidthChecker
import Erdos361.Certificates.Row0Missing13.Width9_3
import Erdos361.Certificates.Row0Missing13.Width17_1
import Erdos361.Certificates.Row0Missing13.Width19_1
import Erdos361.Certificates.Row0Missing13.Width23_1
import Erdos361.Certificates.Row0Missing13.Width27_3
import Erdos361.Certificates.Row0Missing13.Width27_9
import Erdos361.Certificates.Row0Missing13.Width31_1
import Erdos361.Certificates.Row0Missing13.Width51_3

/-! # The missing-thirteen width cases

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- All masks that have a width split tree. -/
def widthCases : List (ℕ × ℕ × ℕ) := [
  (9, 3, 5),
  (17, 1, 29),
  (17, 1, 1161),
  (17, 1, 4257),
  (17, 1, 4369),
  (17, 1, 5249),
  (17, 1, 16649),
  (17, 1, 18441),
  (17, 1, 32789),
  (17, 1, 65921),
  (17, 1, 67617),
  (17, 1, 98561),
  (17, 1, 114689),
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
  (27, 3, 4329637),
  (27, 9, 1575943),
  (27, 9, 4393057),
  (27, 9, 5253141),
  (31, 1, 84431009),
  (31, 1, 151143561),
  (31, 1, 302027337),
  (31, 1, 542124549),
  (31, 1, 1124339809),
  (31, 1, 1175487521),
  (31, 1, 1879109633),
  (31, 1, 2130706433),
  (51, 3, 72654221086885),
  (51, 3, 106670621595745),
  (51, 3, 149826782241329),
  (51, 3, 321077024803105) ]

/-- The masks listed for an order and target. -/
def widthMasks (e b : ℕ) : List ℕ := widthCases.filterMap fun (d, c, mask) =>
  cond (Nat.beq d e && Nat.beq c b) (some mask) none

/-- Each listed mask has a checked width split tree on its reduced labels. -/
theorem widthCases_sound {e b mask : ℕ} (h : (e, b, mask) ∈ widthCases) :
    ∃ (support : List ℕ) (tree : WidthTree),
      CensusKernel.maskOf support = mask ∧ support.all (Nat.blt · e) = true ∧
        tree.check e b support = true := by
  simp only [widthCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩
  · exact ⟨[0, 2], widthTree9_3_5,
      by decide +kernel, by decide +kernel, widthTree9_3_5_ok⟩
  · exact ⟨[0, 2, 3, 4], widthTree17_1_29,
      by decide +kernel, by decide +kernel, widthTree17_1_29_ok⟩
  · exact ⟨[0, 3, 7, 10], widthTree17_1_1161,
      by decide +kernel, by decide +kernel, widthTree17_1_1161_ok⟩
  · exact ⟨[0, 5, 7, 12], widthTree17_1_4257,
      by decide +kernel, by decide +kernel, widthTree17_1_4257_ok⟩
  · exact ⟨[0, 4, 8, 12], widthTree17_1_4369,
      by decide +kernel, by decide +kernel, widthTree17_1_4369_ok⟩
  · exact ⟨[0, 7, 10, 12], widthTree17_1_5249,
      by decide +kernel, by decide +kernel, widthTree17_1_5249_ok⟩
  · exact ⟨[0, 3, 8, 14], widthTree17_1_16649,
      by decide +kernel, by decide +kernel, widthTree17_1_16649_ok⟩
  · exact ⟨[0, 3, 11, 14], widthTree17_1_18441,
      by decide +kernel, by decide +kernel, widthTree17_1_18441_ok⟩
  · exact ⟨[0, 2, 4, 15], widthTree17_1_32789,
      by decide +kernel, by decide +kernel, widthTree17_1_32789_ok⟩
  · exact ⟨[0, 7, 8, 16], widthTree17_1_65921,
      by decide +kernel, by decide +kernel, widthTree17_1_65921_ok⟩
  · exact ⟨[0, 5, 11, 16], widthTree17_1_67617,
      by decide +kernel, by decide +kernel, widthTree17_1_67617_ok⟩
  · exact ⟨[0, 8, 15, 16], widthTree17_1_98561,
      by decide +kernel, by decide +kernel, widthTree17_1_98561_ok⟩
  · exact ⟨[0, 14, 15, 16], widthTree17_1_114689,
      by decide +kernel, by decide +kernel, widthTree17_1_114689_ok⟩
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
  · exact ⟨[0, 2, 5, 7, 12, 17, 22], widthTree27_3_4329637,
      by decide +kernel, by decide +kernel, widthTree27_3_4329637_ok⟩
  · exact ⟨[0, 1, 2, 10, 11, 19, 20], widthTree27_9_1575943,
      by decide +kernel, by decide +kernel, widthTree27_9_1575943_ok⟩
  · exact ⟨[0, 5, 6, 11, 16, 17, 22], widthTree27_9_4393057,
      by decide +kernel, by decide +kernel, widthTree27_9_4393057_ok⟩
  · exact ⟨[0, 2, 4, 11, 13, 20, 22], widthTree27_9_5253141,
      by decide +kernel, by decide +kernel, widthTree27_9_5253141_ok⟩
  · exact ⟨[0, 5, 7, 12, 14, 19, 24, 26], widthTree31_1_84431009,
      by decide +kernel, by decide +kernel, widthTree31_1_84431009_ok⟩
  · exact ⟨[0, 3, 7, 10, 14, 17, 24, 27], widthTree31_1_151143561,
      by decide +kernel, by decide +kernel, widthTree31_1_151143561_ok⟩
  · exact ⟨[0, 3, 6, 9, 12, 15, 25, 28], widthTree31_1_302027337,
      by decide +kernel, by decide +kernel, widthTree31_1_302027337_ok⟩
  · exact ⟨[0, 2, 9, 11, 13, 20, 22, 29], widthTree31_1_542124549,
      by decide +kernel, by decide +kernel, widthTree31_1_542124549_ok⟩
  · exact ⟨[0, 5, 6, 12, 18, 24, 25, 30], widthTree31_1_1124339809,
      by decide +kernel, by decide +kernel, widthTree31_1_1124339809_ok⟩
  · exact ⟨[0, 5, 10, 15, 20, 25, 26, 30], widthTree31_1_1175487521,
      by decide +kernel, by decide +kernel, widthTree31_1_1175487521_ok⟩
  · exact ⟨[0, 12, 13, 14, 15, 28, 29, 30], widthTree31_1_1879109633,
      by decide +kernel, by decide +kernel, widthTree31_1_1879109633_ok⟩
  · exact ⟨[0, 24, 25, 26, 27, 28, 29, 30], widthTree31_1_2130706433,
      by decide +kernel, by decide +kernel, widthTree31_1_2130706433_ok⟩
  · exact ⟨[0, 2, 5, 7, 12, 17, 19, 24, 29, 34, 36, 41, 46], widthTree51_3_72654221086885,
      by decide +kernel, by decide +kernel, widthTree51_3_72654221086885_ok⟩
  · exact ⟨[0, 5, 6, 11, 12, 17, 23, 28, 29, 34, 40, 45, 46], widthTree51_3_106670621595745,
      by decide +kernel, by decide +kernel, widthTree51_3_106670621595745_ok⟩
  · exact ⟨[0, 4, 5, 9, 13, 17, 21, 26, 30, 34, 38, 43, 47], widthTree51_3_149826782241329,
      by decide +kernel, by decide +kernel, widthTree51_3_149826782241329_ok⟩
  · exact ⟨[0, 5, 8, 11, 14, 17, 25, 28, 31, 34, 42, 45, 48], widthTree51_3_321077024803105,
      by decide +kernel, by decide +kernel, widthTree51_3_321077024803105_ok⟩

end Erdos361.Certificates.Row0Missing13
