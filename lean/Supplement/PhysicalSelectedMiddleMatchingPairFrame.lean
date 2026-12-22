module

public import Supplement.PhysicalBlocks
public import Sarkozy.OpsFeature.Matching

/-! Tensorisation of the actual matching triple frame on a pair of paper
blocks. All coordinates of each local triple are distinct at each prime. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.OpsFeature Sarkozy.Mixing

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

abbrev Label (b : Blk) := PartV.BlockLabel (primes b)
abbrev Triple (b : Blk) := ∀ k,ZMod (primes b k) × ZMod (primes b k) × ZMod (primes b k)

def coord (b : Blk) (i : Fin 3) (x : Triple b) : Label b := fun k =>
  ![(x k).1,(x k).2.1,(x k).2.2] i

noncomputable def E (b : Blk) (f : Triple b → ℝ) : ℝ := ∑ x,mEB x*f x
noncomputable def base (b : Blk) (f : Label b → ℝ) : ℝ :=
  ∑ u,prodW (fun k=>unifL (F:=fun k=>ZMod (primes b k)) k) u*f u

noncomputable def frame : ℝ := 1 + 1/19951586

theorem physical_prime_floor (b : Blk) (k) : 19951587 ≤ primes b k := by
  have lo : 19951586 ≤ primes b k := (blockPrimes_mod_ge b k).2
  have hp : primes b k %4=3 := (blockPrimes_mod_ge b k).1
  omega

theorem nonneg_density (b : Blk) (x : Triple b) : 0 ≤ mEB x := by
  apply prod_nonneg
  intro k _
  have hp : (3:ℝ) ≤ primes b k := by exact_mod_cast (show 3≤primes b k by have := physical_prime_floor b k; omega)
  unfold wE
  split_ifs
  · rw [ZMod.card]
    exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
  · exact le_rfl

theorem E_mono (b : Blk) {f g : Triple b → ℝ} (h : ∀ x,f x≤g x) : E b f≤E b g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (nonneg_density b x)

theorem E_nonneg (b : Blk) {f : Triple b → ℝ} (h : ∀ x,0≤f x) : 0≤E b f :=
  sum_nonneg fun x _=>mul_nonneg (nonneg_density b x) (h x)

theorem E_mul (b : Blk) (c : ℝ) (f : Triple b → ℝ) :
    E b (fun x=>c*f x)=c*E b f := by
  simp only [E,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem E_sum (b : Blk) {J : Type} [Fintype J] (f : J → Triple b → ℝ) :
    E b (fun x=>∑j,f j x)=∑j,E b (f j) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem base_sum (b : Blk) {J : Type} [Fintype J] (f : J → Label b → ℝ) :
    base b (fun x=>∑j,f j x)=∑j,base b (f j) := by
  simp only [base,mul_sum]
  exact sum_comm

theorem base_mul (b : Blk) (c : ℝ) (f : Label b → ℝ) :
    base b (fun x=>c*f x)=c*base b f := by
  simp only [base,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem E_comm (b c : Blk) (f : Triple b → Triple c → ℝ) :
    E b (fun x=>E c (f x))=E c (fun y=>E b (fun x=>f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem one_frame (b : Blk) (f : Fin 3 → Label b → ℝ) (hc : ∀ i,base b (f i)=0) :
    E b (fun x=>(∑i,f i (coord b i x))^2) ≤ frame*∑ i,E b (fun x=>f i (coord b i x)^2) := by
  have hp k : (19951587:ℝ) ≤ Fintype.card (ZMod (primes b k)) := by
    rw [ZMod.card]
    exact_mod_cast physical_prime_floor b k
  have h3 k : (3:ℝ) ≤ Fintype.card (ZMod (primes b k)) := (by norm_num : (3:ℝ)≤19951587).trans (hp k)
  have H := matching_frame_actual h3 (by norm_num : (3:ℝ)≤19951587) hp (f 0) (f 1) (f 2) (hc 0) (hc 1) (hc 2)
  have hg : (1+1/((19951587:ℝ)-1)) = frame := by norm_num [frame]
  rw [hg] at H
  have h0 (x : Triple b) : coord b 0 x = fun p=>(x p).1 := rfl
  have h1 (x : Triple b) : coord b 1 x = fun p=>(x p).2.1 := rfl
  have h2 (x : Triple b) : coord b 2 x = fun p=>(x p).2.2 := rfl
  simpa only [Fin.sum_univ_three,E,h0,h1,h2,add_assoc] using H

theorem pair_frame (b c : Blk) (f : Fin 3→Fin 3→Label b→Label c→ℝ)
    (hl : ∀ i j v, base b (fun u=>f i j u v)=0)
    (hr : ∀ i j u, base c (f i j u)=0) :
    E b (fun x=>E c (fun y=>(∑ i,∑ j,f i j (coord b i x) (coord c j y))^2)) ≤
      frame^2*∑ i,∑ j,E b (fun x=>E c (fun y=>f i j (coord b i x) (coord c j y)^2)) := by
  let J (i : Fin 3) (x : Triple b) (y : Triple c) := ∑ j,f i j (coord b i x) (coord c j y)
  let N (i j : Fin 3) (x : Triple b) (y : Triple c) := f i j (coord b i x) (coord c j y)^2
  have left (y : Triple c) := one_frame b (fun i u=>∑ j,f i j u (coord c j y)) (fun i=>by
    rw [base_sum]
    simp only [hl,sum_const_zero])
  have right (i : Fin 3) (x : Triple b) := one_frame c (fun j=>f i j (coord b i x)) (fun j=>hr i j _)
  have hγ : 0 ≤ frame := by norm_num [frame]
  change E b (fun x=>E c (fun y=>(∑ i,J i x y)^2)) ≤ frame^2*∑ i,∑ j,E b (fun x=>E c (N i j x))
  calc _ = E c (fun y=>E b (fun x=>(∑ i,J i x y)^2)) := E_comm b c _
       _ ≤ E c (fun y=>frame*∑ i,E b (fun x=>J i x y^2)) := E_mono c left
       _ = frame*∑ i,E b (fun x=>E c (fun y=>J i x y^2)) := by
           rw [E_mul,E_sum]
           apply congrArg (fun z : ℝ=>frame*z)
           apply sum_congr rfl
           intro _ _
           exact E_comm c b _
       _ ≤ frame*∑ i,E b (fun x=>frame*∑ j,E c (N i j x)) :=
           mul_le_mul_of_nonneg_left (sum_le_sum fun i _=>E_mono b (right i)) hγ
       _ = _ := by
           simp_rw [E_mul,E_sum]
           rw [←mul_sum,pow_two,mul_assoc]

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
