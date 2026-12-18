module

public import Erdos361.Certificates.BandsCoupled.Band13Data

/-! # Kernel checks 2 of band 13 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_200_tabs_ok :
    tablesOK 360360 13 b13_200_top b13_200 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_200_integral_ok :
    integralOK 360360 13 b13_200_top b13_200 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_200_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_200_top b13_200
      ⟨565881121, 39999999999⟩ b13_200_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_201_tabs_ok :
    tablesOK 360360 13 b13_201_top b13_201 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_201_integral_ok :
    integralOK 360360 13 b13_201_top b13_201 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_201_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_201_top b13_201
      ⟨22348175379, 999999999999⟩ b13_201_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_202_tabs_ok :
    tablesOK 360360 13 b13_202_top b13_202 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_202_integral_ok :
    integralOK 360360 13 b13_202_top b13_202 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_202_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_202_top b13_202
      ⟨141416251, 9999999999⟩ b13_202_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_203_tabs_ok :
    tablesOK 360360 13 b13_203_top b13_203 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_203_integral_ok :
    integralOK 360360 13 b13_203_top b13_203 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_203_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_203_top b13_203
      ⟨10705862029, 499999999999⟩ b13_203_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_204_tabs_ok :
    tablesOK 360360 13 b13_204_top b13_204 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_204_integral_ok :
    integralOK 360360 13 b13_204_top b13_204 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_204_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_204_top b13_204
      ⟨11426403019, 499999999999⟩ b13_204_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_205_tabs_ok :
    tablesOK 360360 13 b13_205_top b13_205 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_205_integral_ok :
    integralOK 360360 13 b13_205_top b13_205 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_205_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_205_top b13_205
      ⟨564562301, 24999999999⟩ b13_205_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_206_tabs_ok :
    tablesOK 360360 13 b13_206_top b13_206 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_206_integral_ok :
    integralOK 360360 13 b13_206_top b13_206 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_206_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_206_top b13_206
      ⟨14291511443, 999999999999⟩ b13_206_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_207_tabs_ok :
    tablesOK 360360 13 b13_207_top b13_207 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_207_integral_ok :
    integralOK 360360 13 b13_207_top b13_207 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_207_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_207_top b13_207
      ⟨8608617103, 499999999999⟩ b13_207_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_208_tabs_ok :
    tablesOK 360360 13 b13_208_top b13_208 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_208_integral_ok :
    integralOK 360360 13 b13_208_top b13_208 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_208_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_208_top b13_208
      ⟨5326985663, 249999999999⟩ b13_208_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_209_tabs_ok :
    tablesOK 360360 13 b13_209_top b13_209 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_209_integral_ok :
    integralOK 360360 13 b13_209_top b13_209 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_209_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_209_top b13_209
      ⟨1136380963, 49999999999⟩ b13_209_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_210_tabs_ok :
    tablesOK 360360 13 b13_210_top b13_210 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_210_integral_ok :
    integralOK 360360 13 b13_210_top b13_210 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_210_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_210_top b13_210
      ⟨20771093967, 999999999999⟩ b13_210_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 6 s. -/
theorem b13_211_tabs_ok :
    tablesOK 360360 13 b13_211_top b13_211 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_211_integral_ok :
    integralOK 360360 13 b13_211_top b13_211 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_211_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_211_top b13_211
      ⟨11396548749, 499999999999⟩ b13_211_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_212_tabs_ok :
    tablesOK 360360 13 b13_212_top b13_212 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_212_integral_ok :
    integralOK 360360 13 b13_212_top b13_212 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_212_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_212_top b13_212
      ⟨5516489311, 499999999999⟩ b13_212_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_213_tabs_ok :
    tablesOK 360360 13 b13_213_top b13_213 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_213_integral_ok :
    integralOK 360360 13 b13_213_top b13_213 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_213_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_213_top b13_213
      ⟨12947503299, 999999999999⟩ b13_213_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_214_tabs_ok :
    tablesOK 360360 13 b13_214_top b13_214 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_214_integral_ok :
    integralOK 360360 13 b13_214_top b13_214 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_214_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_214_top b13_214
      ⟨16241531947, 999999999999⟩ b13_214_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_215_tabs_ok :
    tablesOK 360360 13 b13_215_top b13_215 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_215_integral_ok :
    integralOK 360360 13 b13_215_top b13_215 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_215_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_215_top b13_215
      ⟨6831360281, 499999999999⟩ b13_215_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_216_tabs_ok :
    tablesOK 360360 13 b13_216_top b13_216 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_216_integral_ok :
    integralOK 360360 13 b13_216_top b13_216 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_216_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_216_top b13_216
      ⟨11356355097, 499999999999⟩ b13_216_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_217_tabs_ok :
    tablesOK 360360 13 b13_217_top b13_217 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_217_integral_ok :
    integralOK 360360 13 b13_217_top b13_217 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_217_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_217_top b13_217
      ⟨17316404341, 999999999999⟩ b13_217_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_218_tabs_ok :
    tablesOK 360360 13 b13_218_top b13_218 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_218_integral_ok :
    integralOK 360360 13 b13_218_top b13_218 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_218_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_218_top b13_218
      ⟨7184847643, 499999999999⟩ b13_218_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_219_tabs_ok :
    tablesOK 360360 13 b13_219_top b13_219 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_219_integral_ok :
    integralOK 360360 13 b13_219_top b13_219 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_219_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_219_top b13_219
      ⟨1128253917, 49999999999⟩ b13_219_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_220_tabs_ok :
    tablesOK 360360 13 b13_220_top b13_220 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_220_integral_ok :
    integralOK 360360 13 b13_220_top b13_220 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_220_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_220_top b13_220
      ⟨22692394121, 999999999999⟩ b13_220_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_221_tabs_ok :
    tablesOK 360360 13 b13_221_top b13_221 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_221_integral_ok :
    integralOK 360360 13 b13_221_top b13_221 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_221_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_221_top b13_221
      ⟨5750895209, 249999999999⟩ b13_221_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_222_tabs_ok :
    tablesOK 360360 13 b13_222_top b13_222 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_222_integral_ok :
    integralOK 360360 13 b13_222_top b13_222 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_222_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_222_top b13_222
      ⟨3603174877, 199999999999⟩ b13_222_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_223_tabs_ok :
    tablesOK 360360 13 b13_223_top b13_223 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_223_integral_ok :
    integralOK 360360 13 b13_223_top b13_223 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_223_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_223_top b13_223
      ⟨1411597691, 62499999999⟩ b13_223_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_224_tabs_ok :
    tablesOK 360360 13 b13_224_top b13_224 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_224_integral_ok :
    integralOK 360360 13 b13_224_top b13_224 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_224_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_224_top b13_224
      ⟨6365665797, 999999999999⟩ b13_224_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_225_tabs_ok :
    tablesOK 360360 13 b13_225_top b13_225 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_225_integral_ok :
    integralOK 360360 13 b13_225_top b13_225 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_225_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_225_top b13_225
      ⟨22740463707, 999999999999⟩ b13_225_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_226_tabs_ok :
    tablesOK 360360 13 b13_226_top b13_226 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_226_integral_ok :
    integralOK 360360 13 b13_226_top b13_226 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_226_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_226_top b13_226
      ⟨14356264341, 999999999999⟩ b13_226_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_227_tabs_ok :
    tablesOK 360360 13 b13_227_top b13_227 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_227_integral_ok :
    integralOK 360360 13 b13_227_top b13_227 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_227_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_227_top b13_227
      ⟨6742187451, 499999999999⟩ b13_227_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_228_tabs_ok :
    tablesOK 360360 13 b13_228_top b13_228 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_228_integral_ok :
    integralOK 360360 13 b13_228_top b13_228 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_228_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_228_top b13_228
      ⟨11668202137, 499999999999⟩ b13_228_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_229_tabs_ok :
    tablesOK 360360 13 b13_229_top b13_229 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_229_integral_ok :
    integralOK 360360 13 b13_229_top b13_229 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_229_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_229_top b13_229
      ⟨13618175263, 999999999999⟩ b13_229_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_230_tabs_ok :
    tablesOK 360360 13 b13_230_top b13_230 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_230_integral_ok :
    integralOK 360360 13 b13_230_top b13_230 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_230_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_230_top b13_230
      ⟨21299903129, 999999999999⟩ b13_230_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_231_tabs_ok :
    tablesOK 360360 13 b13_231_top b13_231 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_231_integral_ok :
    integralOK 360360 13 b13_231_top b13_231 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_231_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_231_top b13_231
      ⟨23160317877, 999999999999⟩ b13_231_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_232_tabs_ok :
    tablesOK 360360 13 b13_232_top b13_232 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_232_integral_ok :
    integralOK 360360 13 b13_232_top b13_232 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_232_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_232_top b13_232
      ⟨1102784729, 49999999999⟩ b13_232_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_233_tabs_ok :
    tablesOK 360360 13 b13_233_top b13_233 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_233_integral_ok :
    integralOK 360360 13 b13_233_top b13_233 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_233_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_233_top b13_233
      ⟨1711158821, 124999999999⟩ b13_233_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_234_tabs_ok :
    tablesOK 360360 13 b13_234_top b13_234 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_234_integral_ok :
    integralOK 360360 13 b13_234_top b13_234 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_234_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_234_top b13_234
      ⟨11476731437, 499999999999⟩ b13_234_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_235_tabs_ok :
    tablesOK 360360 13 b13_235_top b13_235 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_235_integral_ok :
    integralOK 360360 13 b13_235_top b13_235 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_235_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_235_top b13_235
      ⟨1415613281, 62499999999⟩ b13_235_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_236_tabs_ok :
    tablesOK 360360 13 b13_236_top b13_236 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_236_integral_ok :
    integralOK 360360 13 b13_236_top b13_236 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_236_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_236_top b13_236
      ⟨11502621371, 499999999999⟩ b13_236_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_237_tabs_ok :
    tablesOK 360360 13 b13_237_top b13_237 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_237_integral_ok :
    integralOK 360360 13 b13_237_top b13_237 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_237_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_237_top b13_237
      ⟨3169918283, 499999999999⟩ b13_237_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_238_tabs_ok :
    tablesOK 360360 13 b13_238_top b13_238 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_238_integral_ok :
    integralOK 360360 13 b13_238_top b13_238 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_238_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_238_top b13_238
      ⟨3281328109, 199999999999⟩ b13_238_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_239_tabs_ok :
    tablesOK 360360 13 b13_239_top b13_239 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_239_integral_ok :
    integralOK 360360 13 b13_239_top b13_239 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_239_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_239_top b13_239
      ⟨4570512021, 199999999999⟩ b13_239_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_240_tabs_ok :
    tablesOK 360360 13 b13_240_top b13_240 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_240_integral_ok :
    integralOK 360360 13 b13_240_top b13_240 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_240_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_240_top b13_240
      ⟨18113583833, 999999999999⟩ b13_240_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_241_tabs_ok :
    tablesOK 360360 13 b13_241_top b13_241 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_241_integral_ok :
    integralOK 360360 13 b13_241_top b13_241 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_241_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_241_top b13_241
      ⟨10922004049, 499999999999⟩ b13_241_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_242_tabs_ok :
    tablesOK 360360 13 b13_242_top b13_242 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_242_integral_ok :
    integralOK 360360 13 b13_242_top b13_242 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_242_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_242_top b13_242
      ⟨20285132033, 999999999999⟩ b13_242_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_243_tabs_ok :
    tablesOK 360360 13 b13_243_top b13_243 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_243_integral_ok :
    integralOK 360360 13 b13_243_top b13_243 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_243_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_243_top b13_243
      ⟨18445126627, 999999999999⟩ b13_243_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_244_tabs_ok :
    tablesOK 360360 13 b13_244_top b13_244 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_244_integral_ok :
    integralOK 360360 13 b13_244_top b13_244 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_244_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_244_top b13_244
      ⟨2568200963, 124999999999⟩ b13_244_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_245_tabs_ok :
    tablesOK 360360 13 b13_245_top b13_245 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_245_integral_ok :
    integralOK 360360 13 b13_245_top b13_245 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_245_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_245_top b13_245
      ⟨356759851, 19999999999⟩ b13_245_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_246_tabs_ok :
    tablesOK 360360 13 b13_246_top b13_246 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_246_integral_ok :
    integralOK 360360 13 b13_246_top b13_246 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_246_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_246_top b13_246
      ⟨11497135067, 499999999999⟩ b13_246_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_247_tabs_ok :
    tablesOK 360360 13 b13_247_top b13_247 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_247_integral_ok :
    integralOK 360360 13 b13_247_top b13_247 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_247_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_247_top b13_247
      ⟨2191439089, 99999999999⟩ b13_247_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_248_tabs_ok :
    tablesOK 360360 13 b13_248_top b13_248 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_248_integral_ok :
    integralOK 360360 13 b13_248_top b13_248 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_248_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_248_top b13_248
      ⟨11782240663, 999999999999⟩ b13_248_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_249_tabs_ok :
    tablesOK 360360 13 b13_249_top b13_249 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_249_integral_ok :
    integralOK 360360 13 b13_249_top b13_249 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_249_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_249_top b13_249
      ⟨4580260623, 199999999999⟩ b13_249_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_250_tabs_ok :
    tablesOK 360360 13 b13_250_top b13_250 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_250_integral_ok :
    integralOK 360360 13 b13_250_top b13_250 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_250_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_250_top b13_250
      ⟨6333249331, 499999999999⟩ b13_250_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_251_tabs_ok :
    tablesOK 360360 13 b13_251_top b13_251 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_251_integral_ok :
    integralOK 360360 13 b13_251_top b13_251 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_251_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_251_top b13_251
      ⟨315659021, 15624999999⟩ b13_251_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_252_tabs_ok :
    tablesOK 360360 13 b13_252_top b13_252 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_252_integral_ok :
    integralOK 360360 13 b13_252_top b13_252 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_252_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_252_top b13_252
      ⟨20654457461, 999999999999⟩ b13_252_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_253_tabs_ok :
    tablesOK 360360 13 b13_253_top b13_253 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_253_integral_ok :
    integralOK 360360 13 b13_253_top b13_253 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_253_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_253_top b13_253
      ⟨4568627247, 199999999999⟩ b13_253_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_254_tabs_ok :
    tablesOK 360360 13 b13_254_top b13_254 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_254_integral_ok :
    integralOK 360360 13 b13_254_top b13_254 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_254_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_254_top b13_254
      ⟨8932052313, 999999999999⟩ b13_254_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_255_tabs_ok :
    tablesOK 360360 13 b13_255_top b13_255 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_255_integral_ok :
    integralOK 360360 13 b13_255_top b13_255 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_255_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_255_top b13_255
      ⟨2838410571, 124999999999⟩ b13_255_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_256_tabs_ok :
    tablesOK 360360 13 b13_256_top b13_256 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_256_integral_ok :
    integralOK 360360 13 b13_256_top b13_256 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_256_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_256_top b13_256
      ⟨13747332823, 999999999999⟩ b13_256_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_257_tabs_ok :
    tablesOK 360360 13 b13_257_top b13_257 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_257_integral_ok :
    integralOK 360360 13 b13_257_top b13_257 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_257_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_257_top b13_257
      ⟨4066393111, 199999999999⟩ b13_257_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_258_tabs_ok :
    tablesOK 360360 13 b13_258_top b13_258 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_258_integral_ok :
    integralOK 360360 13 b13_258_top b13_258 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_258_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_258_top b13_258
      ⟨14291511443, 999999999999⟩ b13_258_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_259_tabs_ok :
    tablesOK 360360 13 b13_259_top b13_259 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_259_integral_ok :
    integralOK 360360 13 b13_259_top b13_259 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_259_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_259_top b13_259
      ⟨4038111219, 499999999999⟩ b13_259_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_260_tabs_ok :
    tablesOK 360360 13 b13_260_top b13_260 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_260_integral_ok :
    integralOK 360360 13 b13_260_top b13_260 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_260_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_260_top b13_260
      ⟨6656341599, 499999999999⟩ b13_260_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_261_tabs_ok :
    tablesOK 360360 13 b13_261_top b13_261 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_261_integral_ok :
    integralOK 360360 13 b13_261_top b13_261 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_261_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_261_top b13_261
      ⟨22813759261, 999999999999⟩ b13_261_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_262_tabs_ok :
    tablesOK 360360 13 b13_262_top b13_262 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_262_integral_ok :
    integralOK 360360 13 b13_262_top b13_262 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_262_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_262_top b13_262
      ⟨23563827449, 999999999999⟩ b13_262_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_263_tabs_ok :
    tablesOK 360360 13 b13_263_top b13_263 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_263_integral_ok :
    integralOK 360360 13 b13_263_top b13_263 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_263_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_263_top b13_263
      ⟨288056657, 31249999999⟩ b13_263_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_264_tabs_ok :
    tablesOK 360360 13 b13_264_top b13_264 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_264_integral_ok :
    integralOK 360360 13 b13_264_top b13_264 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_264_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_264_top b13_264
      ⟨11799579181, 499999999999⟩ b13_264_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_265_tabs_ok :
    tablesOK 360360 13 b13_265_top b13_265 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_265_integral_ok :
    integralOK 360360 13 b13_265_top b13_265 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_265_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_265_top b13_265
      ⟨5490927307, 249999999999⟩ b13_265_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_266_tabs_ok :
    tablesOK 360360 13 b13_266_top b13_266 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_266_integral_ok :
    integralOK 360360 13 b13_266_top b13_266 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_266_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_266_top b13_266
      ⟨10647648267, 499999999999⟩ b13_266_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_267_tabs_ok :
    tablesOK 360360 13 b13_267_top b13_267 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_267_integral_ok :
    integralOK 360360 13 b13_267_top b13_267 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_267_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_267_top b13_267
      ⟨4518983897, 199999999999⟩ b13_267_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_268_tabs_ok :
    tablesOK 360360 13 b13_268_top b13_268 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_268_integral_ok :
    integralOK 360360 13 b13_268_top b13_268 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_268_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_268_top b13_268
      ⟨1178201227, 49999999999⟩ b13_268_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_269_tabs_ok :
    tablesOK 360360 13 b13_269_top b13_269 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_269_integral_ok :
    integralOK 360360 13 b13_269_top b13_269 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_269_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_269_top b13_269
      ⟨23636107843, 999999999999⟩ b13_269_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_270_tabs_ok :
    tablesOK 360360 13 b13_270_top b13_270 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_270_integral_ok :
    integralOK 360360 13 b13_270_top b13_270 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_270_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_270_top b13_270
      ⟨1242896183, 62499999999⟩ b13_270_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_271_tabs_ok :
    tablesOK 360360 13 b13_271_top b13_271 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_271_integral_ok :
    integralOK 360360 13 b13_271_top b13_271 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_271_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_271_top b13_271
      ⟨467324449, 49999999999⟩ b13_271_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_272_tabs_ok :
    tablesOK 360360 13 b13_272_top b13_272 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_272_integral_ok :
    integralOK 360360 13 b13_272_top b13_272 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_272_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_272_top b13_272
      ⟨11657522127, 999999999999⟩ b13_272_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_273_tabs_ok :
    tablesOK 360360 13 b13_273_top b13_273 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_273_integral_ok :
    integralOK 360360 13 b13_273_top b13_273 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_273_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_273_top b13_273
      ⟨146807571, 9999999999⟩ b13_273_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_274_tabs_ok :
    tablesOK 360360 13 b13_274_top b13_274 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_274_integral_ok :
    integralOK 360360 13 b13_274_top b13_274 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_274_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_274_top b13_274
      ⟨11822198301, 499999999999⟩ b13_274_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_275_tabs_ok :
    tablesOK 360360 13 b13_275_top b13_275 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_275_integral_ok :
    integralOK 360360 13 b13_275_top b13_275 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_275_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_275_top b13_275
      ⟨4574098667, 199999999999⟩ b13_275_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_276_tabs_ok :
    tablesOK 360360 13 b13_276_top b13_276 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_276_integral_ok :
    integralOK 360360 13 b13_276_top b13_276 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_276_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_276_top b13_276
      ⟨1142162497, 62499999999⟩ b13_276_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_277_tabs_ok :
    tablesOK 360360 13 b13_277_top b13_277 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_277_integral_ok :
    integralOK 360360 13 b13_277_top b13_277 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_277_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_277_top b13_277
      ⟨16597550769, 999999999999⟩ b13_277_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_278_tabs_ok :
    tablesOK 360360 13 b13_278_top b13_278 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_278_integral_ok :
    integralOK 360360 13 b13_278_top b13_278 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_278_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_278_top b13_278
      ⟨7831890291, 999999999999⟩ b13_278_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_279_tabs_ok :
    tablesOK 360360 13 b13_279_top b13_279 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_279_integral_ok :
    integralOK 360360 13 b13_279_top b13_279 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_279_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_279_top b13_279
      ⟨13870284349, 999999999999⟩ b13_279_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 5 s. -/
theorem b13_280_tabs_ok :
    tablesOK 360360 13 b13_280_top b13_280 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_280_integral_ok :
    integralOK 360360 13 b13_280_top b13_280 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_280_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_280_top b13_280
      ⟨1435612309, 62499999999⟩ b13_280_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
