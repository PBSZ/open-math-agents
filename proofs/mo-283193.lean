import OMAStatements.S_mo_283193
import Mathlib

open OMA.S_mo_283193

def s1p0 : Equiv.Perm (Fin 4) := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
def s1p1 : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
def s1p2 : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
def s1p3 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
def s1p4 : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
def s1p5 : Equiv.Perm (Fin 4) := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
def s1p6 : Equiv.Perm (Fin 4) := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
def s1p7 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
def s1p8 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
def s1p9 : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
def s1p10 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
def s1p11 : Equiv.Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
def s1p12 : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
def s1p13 : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
def s1p14 : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
def s1p15 : Equiv.Perm (Fin 4) := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩
def s1p16 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
def s1p17 : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
def s1p18 : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
def s1p19 : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
def s1p20 : Equiv.Perm (Fin 4) := ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩
def s1p21 : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
def s1p22 : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
def s1p23 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem s1_univ : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = {s1p0, s1p1, s1p2, s1p3, s1p4, s1p5, s1p6, s1p7, s1p8, s1p9, s1p10, s1p11, s1p12, s1p13, s1p14, s1p15, s1p16, s1p17, s1p18, s1p19, s1p20, s1p21, s1p22, s1p23} := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_283193.main := by
  intro R _ x
  rw [s1_univ]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  have e0 : (Equiv.Perm.sign s1p0 : ℤ) = 1 := by decide +kernel
  have f0 : x (s1p0 0) * x (s1p0 1) * x (s1p0 2) * x (s1p0 3) = x 0 * x 1 * x 2 * x 3 := rfl
  have e1 : (Equiv.Perm.sign s1p1 : ℤ) = -1 := by decide +kernel
  have f1 : x (s1p1 0) * x (s1p1 1) * x (s1p1 2) * x (s1p1 3) = x 0 * x 1 * x 3 * x 2 := rfl
  have e2 : (Equiv.Perm.sign s1p2 : ℤ) = -1 := by decide +kernel
  have f2 : x (s1p2 0) * x (s1p2 1) * x (s1p2 2) * x (s1p2 3) = x 0 * x 2 * x 1 * x 3 := rfl
  have e3 : (Equiv.Perm.sign s1p3 : ℤ) = 1 := by decide +kernel
  have f3 : x (s1p3 0) * x (s1p3 1) * x (s1p3 2) * x (s1p3 3) = x 0 * x 2 * x 3 * x 1 := rfl
  have e4 : (Equiv.Perm.sign s1p4 : ℤ) = 1 := by decide +kernel
  have f4 : x (s1p4 0) * x (s1p4 1) * x (s1p4 2) * x (s1p4 3) = x 0 * x 3 * x 1 * x 2 := rfl
  have e5 : (Equiv.Perm.sign s1p5 : ℤ) = -1 := by decide +kernel
  have f5 : x (s1p5 0) * x (s1p5 1) * x (s1p5 2) * x (s1p5 3) = x 0 * x 3 * x 2 * x 1 := rfl
  have e6 : (Equiv.Perm.sign s1p6 : ℤ) = -1 := by decide +kernel
  have f6 : x (s1p6 0) * x (s1p6 1) * x (s1p6 2) * x (s1p6 3) = x 1 * x 0 * x 2 * x 3 := rfl
  have e7 : (Equiv.Perm.sign s1p7 : ℤ) = 1 := by decide +kernel
  have f7 : x (s1p7 0) * x (s1p7 1) * x (s1p7 2) * x (s1p7 3) = x 1 * x 0 * x 3 * x 2 := rfl
  have e8 : (Equiv.Perm.sign s1p8 : ℤ) = 1 := by decide +kernel
  have f8 : x (s1p8 0) * x (s1p8 1) * x (s1p8 2) * x (s1p8 3) = x 1 * x 2 * x 0 * x 3 := rfl
  have e9 : (Equiv.Perm.sign s1p9 : ℤ) = -1 := by decide +kernel
  have f9 : x (s1p9 0) * x (s1p9 1) * x (s1p9 2) * x (s1p9 3) = x 1 * x 2 * x 3 * x 0 := rfl
  have e10 : (Equiv.Perm.sign s1p10 : ℤ) = -1 := by decide +kernel
  have f10 : x (s1p10 0) * x (s1p10 1) * x (s1p10 2) * x (s1p10 3) = x 1 * x 3 * x 0 * x 2 := rfl
  have e11 : (Equiv.Perm.sign s1p11 : ℤ) = 1 := by decide +kernel
  have f11 : x (s1p11 0) * x (s1p11 1) * x (s1p11 2) * x (s1p11 3) = x 1 * x 3 * x 2 * x 0 := rfl
  have e12 : (Equiv.Perm.sign s1p12 : ℤ) = 1 := by decide +kernel
  have f12 : x (s1p12 0) * x (s1p12 1) * x (s1p12 2) * x (s1p12 3) = x 2 * x 0 * x 1 * x 3 := rfl
  have e13 : (Equiv.Perm.sign s1p13 : ℤ) = -1 := by decide +kernel
  have f13 : x (s1p13 0) * x (s1p13 1) * x (s1p13 2) * x (s1p13 3) = x 2 * x 0 * x 3 * x 1 := rfl
  have e14 : (Equiv.Perm.sign s1p14 : ℤ) = -1 := by decide +kernel
  have f14 : x (s1p14 0) * x (s1p14 1) * x (s1p14 2) * x (s1p14 3) = x 2 * x 1 * x 0 * x 3 := rfl
  have e15 : (Equiv.Perm.sign s1p15 : ℤ) = 1 := by decide +kernel
  have f15 : x (s1p15 0) * x (s1p15 1) * x (s1p15 2) * x (s1p15 3) = x 2 * x 1 * x 3 * x 0 := rfl
  have e16 : (Equiv.Perm.sign s1p16 : ℤ) = 1 := by decide +kernel
  have f16 : x (s1p16 0) * x (s1p16 1) * x (s1p16 2) * x (s1p16 3) = x 2 * x 3 * x 0 * x 1 := rfl
  have e17 : (Equiv.Perm.sign s1p17 : ℤ) = -1 := by decide +kernel
  have f17 : x (s1p17 0) * x (s1p17 1) * x (s1p17 2) * x (s1p17 3) = x 2 * x 3 * x 1 * x 0 := rfl
  have e18 : (Equiv.Perm.sign s1p18 : ℤ) = -1 := by decide +kernel
  have f18 : x (s1p18 0) * x (s1p18 1) * x (s1p18 2) * x (s1p18 3) = x 3 * x 0 * x 1 * x 2 := rfl
  have e19 : (Equiv.Perm.sign s1p19 : ℤ) = 1 := by decide +kernel
  have f19 : x (s1p19 0) * x (s1p19 1) * x (s1p19 2) * x (s1p19 3) = x 3 * x 0 * x 2 * x 1 := rfl
  have e20 : (Equiv.Perm.sign s1p20 : ℤ) = 1 := by decide +kernel
  have f20 : x (s1p20 0) * x (s1p20 1) * x (s1p20 2) * x (s1p20 3) = x 3 * x 1 * x 0 * x 2 := rfl
  have e21 : (Equiv.Perm.sign s1p21 : ℤ) = -1 := by decide +kernel
  have f21 : x (s1p21 0) * x (s1p21 1) * x (s1p21 2) * x (s1p21 3) = x 3 * x 1 * x 2 * x 0 := rfl
  have e22 : (Equiv.Perm.sign s1p22 : ℤ) = -1 := by decide +kernel
  have f22 : x (s1p22 0) * x (s1p22 1) * x (s1p22 2) * x (s1p22 3) = x 3 * x 2 * x 0 * x 1 := rfl
  have e23 : (Equiv.Perm.sign s1p23 : ℤ) = 1 := by decide +kernel
  have f23 : x (s1p23 0) * x (s1p23 1) * x (s1p23 2) * x (s1p23 3) = x 3 * x 2 * x 1 * x 0 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, one_smul, neg_smul, Matrix.neg_apply, zsmul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
  ring