module

public import Supplement.SelectedSignedPinnedSchur

/-! Uniform price of the three component normalizations and repairs in the
signed record, evaluated from their exact rational expressions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold

open Sarkozy.SignedComponents Sarkozy.SignedDecompCrude Sarkozy.MainFinal2

theorem normalization_price {p : ℕ} (hp : 2^24 ≤ p) : κRec p ≤ 14/25 := by
  have hp' : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  let v := √(p:ℝ) - 4096
  have hv : 0 ≤ v := sub_nonneg.mpr (sqrt_ge4096 hp')
  have hroot : √(p:ℝ) = 4096+v := by dsimp [v]; ring
  have heq : (p:ℝ) = (4096+v)^2 := by rw [←hroot,Real.sq_sqrt (Nat.cast_nonneg _)]
  let n := (4096+v)^2
  have hN : (p:ℝ) = n := heq
  have hn : 16777216 ≤ n := hN ▸ hp'
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n-2 := by linarith
  have hn3 : 0 < n-3 := by linarith
  have hn4 : 0 < n-4 := by linarith
  have hn10 : 0 < n-10 := by linarith
  let D := (n-3)*(n-4)
  have hD : 0 < D := mul_pos hn3 hn4
  have hD' : 0 < D-2*n := by dsimp only [D]; nlinarith [mul_nonneg (by linarith : 0 ≤ n-10) hn0.le]
  let mnum := 20*D+(n+10)*(2*n)
  let mden := (n-10)*(D-2*n)
  have hmd : 0 < mden := mul_pos hn10 hD'
  have e : Sarkozy.SignedEstimates.e0 n = 2*n/D := rfl
  have hde : 1-2*n/D = (D-2*n)/D := by field_simp
  have hdn : 1-10/n = (n-10)/n := by field_simp
  have hm : Mc (10/n) (2*n/D) = mnum/mden := by
    unfold Mc
    rw [hde,hdn]
    dsimp only [mnum,mden]
    field_simp
    ring
  unfold κRec Mbar X1C X2C Hp
  rw [hroot,hN,e,hm]
  unfold deltaC
  rw [hde,hdn]
  norm_num only [tPaper]
  field_simp
  have hden : 0 < D-n*2 := by linarith
  field_simp [hden.ne']
  dsimp only [mnum,mden,D,n]
  rw [←sub_nonneg]
  ring_nf
  positivity

end Sarkozy.RecordInduction.VerifiedFold
