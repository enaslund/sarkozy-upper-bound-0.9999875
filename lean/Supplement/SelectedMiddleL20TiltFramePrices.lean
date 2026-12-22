module

public import Supplement.SelectedMiddleL20TiltActiveFrame

/-! Physical Gram entry ceilings for active features with at most four labels.
The constants distinguish overlapping, disjoint and singleton supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.Recentering
open scoped symmDiff

def memPrice (k : ℕ) := if k≤3 then 1 else 3
def starPrice (d : ℕ) := if d≤2 then 2 else if d=3 then 3 else 4
def singleStar (i : Fin 6) (S : Finset (Fin 6)) := if i∈S then memPrice S.card else S.card+1

def scale : Idx18→Idx18→ℕ
  | .inl _,.inl _ => 2
  | .inl i,.inr S => singleStar i S.val
  | .inr S,.inl j => singleStar j S.val
  | .inr S,.inr T => starPrice (S.val ∆ T.val).card

def groupPrice (s : Bool) : ℕ := if s then 32 else 3

theorem scale_symmetric : ∀ a b,scale a b=scale b a := by decide +kernel

theorem row_price : ∀ s (a : Group s),(∑ b : Group s, if a=b then 0 else scale a.val b.val)≤groupPrice s := by
  intro s; cases s <;> decide +kernel

theorem support_geometry : (∀ S : ↥twelve,2≤S.val.card ∧ S.val.card≤4) ∧
    ∀ s (a b : Group s) (S T : ↥twelve),a.val=Sum.inr S→b.val=Sum.inr T→(S.val ∆ T.val).card≤4 ∧ (S.val∩T.val).card≤4 := by
  constructor
  · decide +kernel
  · intro s;cases s <;> decide +kernel

private theorem price {n r k : ℝ} (h : Small r) (hk : 0≤k) (hp : n≤(k*r)^2*(1-r^2)^2) :
    Real.sqrt (n/(1-r^2)^2)≤k*r := by
  apply Real.sqrt_le_iff.mpr
  have pos : 0<1-r^2 := by have b := mul_le_mul_of_nonneg_left h.2 h.1.le;nlinarith only [b,h.2]
  exact ⟨mul_nonneg hk h.1.le,(div_le_iff₀ (sq_pos_of_pos pos)).mpr hp⟩

private theorem star_poly (d : ℕ) (hd : d≤4) {r : ℝ} (h : Small r) :
    let a : ℝ := if d≤1 then 0 else if d=2 then r^2 else ((d:ℝ)-1)*r
    (a+13*r^2)^2+r^2*(7/2)≤((starPrice d:ℝ)*r)^2*(1-r^2)^2 := by
  interval_cases d <;> norm_num [starPrice] <;> tilted_polynomial

private theorem mem_poly (k : ℕ) (hk : 2≤k) (hk4 : k≤4) {r : ℝ} (h : Small r) :
    let a : ℝ := if k-1≤1 then 0 else if k-1=2 then r^2 else (((k-1:ℕ):ℝ)-1)*r
    r^2*(((k:ℝ)-1)*r)^2+(a+r^2)^2≤((memPrice k:ℝ)*r)^2*(1-r^2)^2 := by
  interval_cases k <;> norm_num [memPrice] <;> tilted_polynomial

private theorem out_poly (k : ℕ) (hk : 2≤k) (hk4 : k≤4) {r : ℝ} (h : Small r) :
    r^2*(1+((k:ℝ)-1)*r)^2+(k:ℝ)^2*r^2≤(((k+1:ℕ):ℝ)*r)^2*(1-r^2)^2 := by
  interval_cases k <;> norm_num <;> tilted_polynomial

variable {p : ℕ}

private theorem pivot_scalar {q : ℝ} (hq : 1024≤q) {d : ℕ} (hd : d≤2) :
    0<q-softError q d-2^d*5 ∧ 2^d/(q-softError q d-2^d*5)≤(9/2)/q := by
  have pos : 0<q-softError q d-2^d*5 := by
    interval_cases d <;> norm_num [softError,gradedA,gradedB] <;> linarith
  refine ⟨pos,?_⟩
  rw [div_le_div_iff₀ pos (by linarith : 0<q)]
  interval_cases d <;> norm_num [softError,gradedA,gradedB] <;> linarith

theorem pivot [Fact p.Prime] (hp : 2^30≤p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (j : Fin 6)
    (x : Fin 6→ZMod p) (t : ZMod p) (hx : graphWeight G6 hne x≠0) :
    condLaw (graphWeight G6 hne) j x t≤(9/2:ℝ)/p := by
  have he : (Fintype.card (Fin 6):ℝ)-1=5 := by norm_num
  obtain ⟨d,z⟩ := pivot_scalar (q:=(p:ℝ)) (by exact_mod_cast (show 1024≤p by omega)) (CoherentFrame.g6_degree j)
  have dp : 0<(p:ℝ)-softError p (nbrCount G6 (univ.erase j) j)-
      2^nbrCount G6 (univ.erase j) j*((Fintype.card (Fin 6):ℝ)-1) := by rw [he];exact d
  have e := graphWeight_condLaw_le w G6 hne j dp x t hx
  rw [he] at e;exact e.trans z

theorem vv_price (hp : 2^30≤p) :
    Real.sqrt ((p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ (2:ℝ)*rp p := by
  have h : Small (rp p) := by simpa [rp,one_div] using small_of_prime hp
  rw [←rp_sq]
  apply price h (by norm_num)
  tilted_polynomial

theorem vs_mem_price (hp : 2^30≤p) {k : ℕ} (hk : 2≤k) (hk4 : k≤4) :
    Real.sqrt (((p:ℝ)⁻¹*(((k:ℝ)-1)*rp p)^2+(aConst p (k-1)+(p:ℝ)⁻¹)^2)/(1-(p:ℝ)⁻¹)^2)
      ≤ (memPrice k:ℝ)*rp p := by
  have h : Small (rp p) := by simpa [rp,one_div] using small_of_prime hp
  unfold aConst;rw [←rp_sq]
  apply price h (by positivity) (mem_poly k hk hk4 h)

theorem vs_out_price (hp : 2^30≤p) {k : ℕ} (hk : 2≤k) (hk4 : k≤4) :
    Real.sqrt ((rp p^2*(1+((k:ℝ)-1)*rp p)^2+(k:ℝ)^2*(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2)
      ≤ ((k+1:ℕ):ℝ)*rp p := by
  have h : Small (rp p) := by simpa [rp,one_div] using small_of_prime hp
  rw [←rp_sq];exact price h (by positivity) (out_poly k hk hk4 h)

theorem ss_price (hp : 2^30≤p) {k l d c : ℕ} (hk : 2≤k) (hk4 : k≤4) (hl : 2≤l) (hl4 : l≤4)
    (hd : d≤4) (hc : c≤4) :
    Real.sqrt (((aConst p d+((c:ℝ)+((k:ℝ)-1)*((l:ℝ)-1))*(p:ℝ)⁻¹)^2+
      (p:ℝ)⁻¹*((9/2:ℝ)-1))/(1-(p:ℝ)⁻¹)^2) ≤ (starPrice d:ℝ)*rp p := by
  have h : Small (rp p) := by simpa [rp,one_div] using small_of_prime hp
  let b : ℝ := (c:ℝ)+((k:ℝ)-1)*((l:ℝ)-1)
  have k1 : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤k by omega))
  have l1 : 0≤(l:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤l by omega))
  have b0 : 0≤b := add_nonneg (Nat.cast_nonneg c) (mul_nonneg k1 l1)
  have b1 : b≤13 := by
    have kk : (k:ℝ)≤4 := by exact_mod_cast hk4
    have ll : (l:ℝ)≤4 := by exact_mod_cast hl4
    have cc : (c:ℝ)≤4 := by exact_mod_cast hc
    have bl := mul_le_mul (show (k:ℝ)-1≤3 by linarith) (show (l:ℝ)-1≤3 by linarith) l1 (by norm_num : (0:ℝ)≤3)
    dsimp only [b];linarith only [cc,bl]
  have a0 := CoherentFrame.aConst_nonneg (p:=p) d
  have u := pow_le_pow_left₀ (add_nonneg a0 (mul_nonneg b0 (sq_nonneg (rp p))))
    (add_le_add (le_refl (aConst p d)) (mul_le_mul_of_nonneg_right b1 (sq_nonneg (rp p)))) 2
  rw [←rp_sq]
  apply price h (by positivity)
  apply (add_le_add u (le_refl (rp p^2*((9/2:ℝ)-1)))).trans
  unfold aConst;rw [←rp_sq];norm_num only
  exact star_poly d hd h

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
