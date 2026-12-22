module

public import Supplement.SelectedFoldLowArms
public import Supplement.SelectedReservedLowFrameEnergy

/-! Armwise restricted operator bounds give a weighted Parseval bound for the masked frame. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open scoped BigOperators
open MatchTail (J)
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

open LayerFold.Joint.Certificate (scaled_ip bessel)
abbrev SetIndex := ↥J

noncomputable def armCoord (ν : I→FiniteLaw (ZMod p)) (Ω : Finset (ZMod p))
    (f : Flat p→ℝ) (s : Finset I) (t : ZMod p) : ℝ :=
  if t∈Ω then (wa s*(√(p:ℝ))⁻¹)⁻¹*wStar ν s f t else 0

theorem energy_one (ν : I→FiniteLaw (ZMod p)) (hd : ∀ i t,(ν i).weight t≤κ/p)
    (Ω : Finset (ZMod p)) (raw : ∀ s∈J,∀ h : ZMod p→ℝ,(∀t,t∉Ω → h t=0) →
      ip (blockLaw ν) (wOp ν s h) (wOp ν s h) ≤ (wa s)^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h)
    (f : Flat p→ℝ) (hf : (blockLaw ν).expect f=0) :
    let μ := FiniteLaw.uniform (ZMod p)
    let u := featU ν κ f
    let a := armCoord ν Ω f
    (∑i,ip μ (u i) (u i))+(∑s∈J,ip μ (a s) (a s)) ≤ ip (blockLaw ν) f f := by
  classical
  intro μ u a
  let r := (√(p:ℝ))⁻¹
  let cu := (Real.sqrt κ)⁻¹
  let cw := fun s : SetIndex=>(wa s*r)⁻¹
  let FU := fun (i : I) (x : I→ZMod p)=>cu*uOp ν i (u i) x
  let FA := fun (s : SetIndex) (x : I→ZMod p)=>cw s*wOp ν s (a s) x
  let sect : I ⊕ SetIndex→Finset I := Sum.elim (fun i=>{i}) Subtype.val
  have ns (i : I) (s : SetIndex) : ({i}:Finset I)≠s.val := by
    intro e
    have h := (by decide +kernel : ∀T∈J,2≤T.card) s.val s.property
    rw [←e,card_singleton] at h
    omega
  have inject : Function.Injective sect := by
    rintro (i|s) (j|t) h
    · exact congrArg Sum.inl (singleton_inj.mp h)
    · exact (ns i t h).elim
    · exact (ns j s h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have ex (i : I⊕SetIndex) : Star.ExactSupport ν (sect i) (Sum.elim FU FA i) := by
    rcases i with i|s
    · exact exactSupport_const_mul ν (uOp_exactSupport ν i (u i)) _
    · exact exactSupport_const_mul ν (wOp_exactSupport ν s (a s)) _
  have orth (i j : I⊕SetIndex) (n : i≠j) := Star.hoeffding_orthogonal ν (fun e=>n (inject e)) (ex i) (ex j)
  let e : I⊕SetIndex→ℝ := Sum.elim (fun i=>ip μ (u i) (u i)) (fun s=>ip μ (a s) (a s))
  have sq : Real.sqrt κ ^2=κ := Real.sq_sqrt (by norm_num [κ,ws])
  have pos : 0<Real.sqrt κ := Real.sqrt_pos.mpr (by norm_num [κ,ws])
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r0 : 0<r := by dsimp only [r];positivity
  have ca : cu*cu*κ=1 := by dsimp only [cu];field_simp [pos.ne'];rw [sq];norm_num [κ,ws]
  have cb (s : SetIndex) : cw s*cw s*((wa s)^2*(p:ℝ)⁻¹)=1 := by
    have rr : r^2=(p:ℝ)⁻¹ := by dsimp only [r];rw [inv_pow,Real.sq_sqrt pp.le]
    have cancel (a b : ℝ) (ha : a≠0) (hb : b≠0) : (a*b)⁻¹*(a*b)⁻¹*(a^2*b^2)=1 := by field_simp
    rw [←rr];exact cancel _ _ (wa_pos s).ne' r0.ne'
  have z (s : SetIndex) (v : ZMod p) (h : v∉Ω) : a s v=0 := by simp [a,armCoord,h]
  have norm (i : I⊕SetIndex) : ip (blockLaw ν) (Sum.elim FU FA i) (Sum.elim FU FA i)≤e i := by
    rcases i with i|s
    · change ip _ (fun x=>cu*uOp ν i (u i) x) (fun x=>cu*uOp ν i (u i) x)≤_
      rw [scaled_ip]
      have v := mul_le_mul_of_nonneg_left (ip_uOp_self_le ν i (hd i) (u i)) (mul_self_nonneg cu)
      change _ ≤ ip μ (u i) (u i)
      simpa only [←mul_assoc,ca,one_mul] using v
    · change ip _ (fun x=>cw s*wOp ν s (a s) x) (fun x=>cw s*wOp ν s (a s) x)≤_
      rw [scaled_ip]
      have v := mul_le_mul_of_nonneg_left (raw s s.property (a s) (z s)) (mul_self_nonneg (cw s))
      change _ ≤ ip μ (a s) (a s)
      change _≤(cw s*cw s)*((wa s)^2*(p:ℝ)⁻¹*ip μ (a s) (a s)) at v
      simpa only [←mul_assoc,cb,one_mul] using v
  have adj (i : I⊕SetIndex) : ip (blockLaw ν) (Sum.elim FU FA i) f=e i := by
    rcases i with i|s
    · change ip _ (fun x=>cu*uOp ν i (u i) x) f=ip μ (u i) (u i)
      have h := scaled_ip (blockLaw ν) cu 1 (uOp ν i (u i)) f
      simp only [one_mul,mul_one] at h
      rw [h,ip_uOp_adj ν i _ hf]
      unfold ip
      rw [←FiniteLaw.expect_const_mul]
      exact μ.expect_congr fun t=>by change cu*(u i t*uStar ν i f t)=u i t*(cu*uStar ν i f t);ring
    · change ip _ (fun x=>cw s*wOp ν s (a s) x) f=ip μ (a s) (a s)
      have h := scaled_ip (blockLaw ν) (cw s) 1 (wOp ν s (a s)) f
      simp only [one_mul,mul_one] at h
      rw [h,ip_wOp]
      unfold ip
      rw [←FiniteLaw.expect_const_mul]
      apply μ.expect_congr
      intro t
      by_cases yes : t∈Ω
      · have t0 : a s t=cw s*wStar ν s f t := ite_eq_left yes
        rw [t0];ring
      · rw [z s t yes];ring
  have ans := bessel (blockLaw ν) (Sum.elim FU FA) f e orth adj norm
  rw [←Finset.sum_coe_sort J (fun s=>ip μ (a s) (a s))]
  simpa only [Fintype.sum_sum_type,e,Sum.elim_inl,Sum.elim_inr] using ans

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
