/-
Faithful two-dimensional representations over the field of three elements.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Examples

@[expose] public section

namespace GroupMatching

private abbrev Mat23 := Matrix (Fin 2) (Fin 2) (ZMod 3)

private def rotation : Mat23 := !![0, 1; -1, 0]

private def quaternionMatrix : QuaternionGroup 2 → Mat23
  | .a i => rotation ^ i.val
  | .xa i => !![1, 1; 1, -1] * rotation ^ i.val

private def dihedralMatrix : DihedralGroup 4 → Mat23
  | .r i => rotation ^ i.val
  | .sr i => !![1, 0; 0, -1] * rotation ^ i.val

/-- The same order-four rotation admits both a quaternionic generator and a reflection. -/
theorem ex_q8_d8_gl23_proved :
    (∃ f : QuaternionGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        Function.Injective f) ∧
      ∃ f : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        Function.Injective f := by
  let q : QuaternionGroup 2 →* Mat23 :=
    { toFun := quaternionMatrix
      map_one' := by decide
      map_mul' := by decide }
  let d : DihedralGroup 4 →* Mat23 :=
    { toFun := dihedralMatrix
      map_one' := by decide
      map_mul' := by decide }
  have hq : ∀ x y : QuaternionGroup 2, quaternionMatrix x = quaternionMatrix y → x = y := by decide
  have hd : ∀ x y : DihedralGroup 4, dihedralMatrix x = dihedralMatrix y → x = y := by decide
  exact ⟨⟨q.toHomUnits, fun {x y} h => hq x y (congrArg Units.val h)⟩,
    ⟨d.toHomUnits, fun {x y} h => hd x y (congrArg Units.val h)⟩⟩

end GroupMatching
