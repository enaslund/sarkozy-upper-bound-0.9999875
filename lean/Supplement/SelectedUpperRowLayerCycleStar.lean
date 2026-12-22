module

public import Supplement.SelectedUpperRowLayerCycleSingleton
public import Supplement.SelectedUpperRowLayerCycleMean

/-! The two arms at each cycle coordinate form a partial permutation.
Together with the disjoint-support singleton bound the centered star
costs at most 8.2/√p under the genuine pinned reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
open Sarkozy.JointRows.PaleyGauss
open ReservedFold (unitLaw)
variable {p : ℕ} [Fact p.Prime]
def arm (i : Fin 3) := (univ : Finset (Fin 3)).erase i
private theorem arms : (∀i,arm i∈sets2 (Fin 3) ∧ (arm i).card=2) ∧ Function.Injective arm := by decide
private theorem arm_prod : ∀ (i : Fin 3) (s : Finset (Fin 3)),s∈sets2 (Fin 3) →
    (∏j∈s,sign i j)=(if s=arm i then -1 else 0 : ℤ) ∧ (∏j∈s,sign j i)=(if s=arm i then -1 else 0 : ℤ) := by decide

private theorem coeffs (h3 : p%4=3) (i : Fin 3) (s : Finset (Fin 3)) (hs : s∈sets2 (Fin 3)) :
    rowParityCoef (p:=p) D i s=(if s=arm i then -1 else 0) ∧ coefB D i s=(if s=arm i then -1 else 0) := by
  have h := arm_prod i s hs
  have row : (∏j∈s,D i j) = (if s=arm i then -1 else 0) := by
    simpa only [D,Int.cast_prod,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_zero] using congrArg (Int.cast (R:=ℝ)) h.1
  have col : (∏j∈s,D j i) = (if s=arm i then -1 else 0) := by
    simpa only [D,Int.cast_prod,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_zero] using congrArg (Int.cast (R:=ℝ)) h.2
  refine ⟨?_,col⟩
  unfold rowParityCoef
  rw [row];split
  next e => rw [e,(arms.1 i).2,chiR,chi_neg_one h3];norm_num
  next _ => rw [mul_zero]

noncomputable abbrev armEnergy (v : Finset (Fin 3)→ZMod p→ℝ) := √(∑j∈sets2 (Fin 3),nrm (unitLaw p) (v j)^2)

private theorem arm_slice (v : Finset (Fin 3)→ZMod p→ℝ) : energy (fun i=>v (arm i))≤armEnergy v := by
  apply Real.sqrt_le_sqrt
  change (∑i,nrm (unitLaw p) (v (arm i))^2)≤_
  rw [←sum_image (f:=fun j=>nrm (unitLaw p) (v j)^2) arms.2.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>sq_nonneg _)
  rintro _ hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact (arms.1 i).1

private theorem dot_bound (u v : Fin 3→ZMod p→ℝ) : |∑i,ip (unitLaw p) (u i) (v i)|≤energy u*energy v :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _i _=>abs_ip_le _ _ _).trans
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))

private theorem cross {a b c d m n : ℝ} (hm : 0 ≤ m) (hn : 0≤n) (hc : 0≤c) (hd : 0≤d)
    (h : a^2+b^2 ≤ m^2) (k : c^2+d^2≤n^2) :
    (3/2)*a*c+a*d+b*c≤2*m*n := by
  let v := (3/2)*c+d
  have v0 : 0≤v := by dsimp [v];positivity
  have cv : v^2+c^2≤(2*n)^2 := by dsimp only [v];nlinarith only [k,sq_nonneg (d-c/2)]
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (![a,b] : Fin 2→ℝ) (![v,c] : Fin 2→ℝ)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have gh : √(a^2+b^2) ≤ m := by simpa only [Real.sqrt_sq hm] using Real.sqrt_le_sqrt h
  have gk : √(v^2+c^2)≤2*n := by simpa only [Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ)≤2) hn)] using Real.sqrt_le_sqrt cv
  have q := hh.trans (mul_le_mul gh gk (Real.sqrt_nonneg _) hm)
  dsimp only [v] at q
  nlinarith only [q]

private theorem mform_bound (h3 : p%4=3) (u v : Fin 3→ZMod p→ℝ) (l s : Finset (Fin 3)→ZMod p→ℝ)
    (disj : ∀i j,i≠j → ∀t,v i t*v j t=0) {m n : ℝ} (hm : 0 ≤ m) (hn : 0≤n)
    (hf : (energy u)^2+(armEnergy l)^2 ≤ m^2) (hg : (energy v)^2+(armEnergy s)^2≤n^2) :
    |mForm D (sets2 (Fin 3)) (rowParityCoef (p:=p) D) (sets2 (Fin 3)) (coefB D) u l v s|≤2*m*n := by
  let I := sets2 (Fin 3)
  have terms (i : Fin 3) (a : Finset (Fin 3)→ℝ) (q : Finset (Fin 3)→ℝ)
      (hq : ∀t∈I,q t=if t=arm i then -1 else 0) : (∑t∈I,q t*a t)= -a (arm i) := by
    rw [sum_congr rfl (fun t ht=>congrArg (·*a t) (hq t ht))]
    simp [ite_mul,(arms.1 i).1,I]
  have e1 : (∑i,∑t∈I,rowParityCoef (p:=p) D i t*ip (unitLaw p) (u i) (s t))= -(∑i,ip (unitLaw p) (u i) (s (arm i))) := by
    rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;exact terms i _ _ (fun t ht=>(coeffs h3 i t ht).1)
  have e2 : (∑j,∑t∈I,coefB D j t*ip (unitLaw p) (l t) (v j))= -(∑j,ip (unitLaw p) (l (arm j)) (v j)) := by
    rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;exact terms i _ _ (fun t ht=>(coeffs h3 i t ht).2)
  unfold mForm; rw [e1,e2]
  apply (abs_add_le ..).trans;apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_neg,abs_neg]
  have A := (dot_bound u (fun i=>s (arm i))).trans (mul_le_mul_of_nonneg_left (arm_slice s) (Real.sqrt_nonneg _))
  have B := (dot_bound (fun i=>l (arm i)) v).trans (mul_le_mul_of_nonneg_right (arm_slice l) (Real.sqrt_nonneg _))
  exact (add_le_add (add_le_add (singleton h3 u v disj) A) B).trans
    (cross hm hn (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hf hg)

theorem star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) :
    PerpBound (ref hp h3 W b hb t) (Coll.starKer (F:=ZMod p) sign) ((82/10)*(√(p:ℝ))⁻¹) := by
  let ν := coord hp h3 W b hb t
  let μ := blockLaw ν
  let κ : ℝ := 4001/1000
  let r := (√(p:ℝ))⁻¹
  let I := sets2 (Fin 3)
  have hκ : 0<κ := by norm_num [κ]
  have hd := coord_density hp h3 W b hb t
  have hr : 0≤r := by dsimp only [r];positivity
  have hR : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  intro f g hf hg
  have E (a : T p→ℝ) (ha : μ.expect a=0) : (energy (featU ν κ a))^2+(armEnergy (featW ν κ a))^2≤nrm μ a^2 := by
    have e := PathFrame.coefficients h3 ν hκ (fun _=>κ) (fun _=>hκ) hd hd I (fun _ h=>mem_sets2.mp h) ha
    rw [Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _)),Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simpa only [nrm_sq_eq_ip] using e
  have disj (i j : Fin 3) (ne : i≠j) (z : ZMod p) : featU ν κ g i z*featU ν κ g j z=0 := by
    by_cases h : (ν i).weight z=0
    · rw [ustar_zero ν κ g i z h,zero_mul]
    · rw [ustar_zero ν κ g j z (no_overlap hp h3 W b hb t i j ne z h),mul_zero]
  have pure := mform_bound h3 _ _ _ _ disj (FiveType.nrm_nonneg μ f) (FiveType.nrm_nonneg μ g) (E f hf) (E g hg)
  have hd' (i j : Fin 3) : |D i j|≤1 := by rcases signs i j with h|h|h <;> simp [D,h]
  have β0 : 0≤1024*r := by positivity
  have mean := meanKernelPrime_bound (by omega : p≠2) ν D I hκ.le β0 (by linarith : 1024*r≤1)
    hd' hd (coord_mean hp h3 W b hb t) f g hf hg
  have nI : I.card=4 := by decide
  simp only [nI,Fintype.card_fin,Nat.cast_ofNat] at mean
  rw [show Coll.starKer (F:=ZMod p) sign=starKernel D I from funext fun x=>funext fun y=>starKer_eq_starKernel h3 _ signs x y,
    kf_eq_bform,show (starKernel D I : T p→T p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν D I x y,bform_add,
    pure_block_identity ν ν D I (rowParityCoef (p:=p) D) I (coefB D) hκ f g hf hg]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg hκ.le hr)]
  apply (add_le_add (mul_le_mul_of_nonneg_left pure (mul_nonneg hκ.le hr)) mean).trans
  have small : 2*κ+(2*3*4*2^3*κ)*(1024*r)≤82/10 := by dsimp only [κ];linarith
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small hr)
    (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g)
  change _≤(82/10)*r*nrm μ f*nrm μ g
  dsimp only [μ,r] at H ⊢
  linarith only [H]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
