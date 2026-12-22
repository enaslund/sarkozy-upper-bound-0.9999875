module

public import Supplement.SelectedMiddleRootTiltRows
public import Supplement.SelectedMiddleL21Lower

/-! Rational prices for the residual in the six individual-square records.
The two prices round up the raw operator and row coefficients of the selected
triangle resummation. The gates compare them with the actual published parameters. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
open Sarkozy.Cuts Sarkozy.PartV Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.RecordInduction.Selected

def piece (j : Fin 6) : Fin 33 := ⟨26+j.val,by omega⟩

def coefficient : Fin 6 → ℚ := ![711/4096,1021/4096,1455/4096,833/1024,3851/4096,4049/4096]
def opPrice : Fin 6 → ℚ := ![6503242107041/1000000000000,6707620623831/1000000000000,
  710909423343/100000000000,2096222164861/200000000000,319451874611/31250000000,4593575649341/500000000000]
def rowPrice : Fin 6 → ℚ := ![67409413511112849/1000000000000,612339699560627/6250000000,
  2925165904459609/20000000000,214436899475918617/500000000000,528171817064222077/1000000000000,
  142117159866947131/250000000000]
def radius : Fin 6 → ℚ := ![1/32768,10789593218789/500000000000000000,1/65536,1/131072,
  1/262144,953674316407/1000000000000000000]
def Q (j : Fin 6) : ℚ := 1/(pieceStart (piece j):ℚ)
def massFloor (j : Fin 6) : ℚ := (1+(coefficient j)^2)*(1-1600*Q j)
def beta (j : Fin 6) : ℚ := ((2*coefficient j+opPrice j)*radius j+5*(coefficient j)^2*Q j)/massFloor j

theorem selected_root (j : Fin 6) : root (piece j) = .individual (coefficient j) := by
  fin_cases j <;> rfl

theorem gates : ∀ j : Fin 6, 0≤opPrice j ∧ 0≤rowPrice j ∧ 0≤radius j ∧ Q j≤(radius j)^2 ∧
    0 < massFloor j ∧ beta j<1 ∧ opPrice j/massFloor j≤(params (piece j) .layer).g ∧
    Q j*(rowPrice j/massFloor j)^2/(1-beta j)≤(params (piece j) .layer).B := by decide +kernel

theorem weight_floor {u q r : ℝ} (hu : 0≤u) (hu1 : u≤1) (hq0 : 0≤q)
    (hq : q≤1/2^30) (hr0 : 0≤r) (hr : r≤1/2^15) :
    (1+u^2)*(1-800*q) ≤ Layer.zI u q r := by
  have hhalf : (1:ℝ)/2 ≤ 1-q := by linarith only [hq]
  have hden : (3:ℝ)/4 ≤ 1-36*q := by linarith only [hq]
  have hqr := mul_le_mul_of_nonneg_left (hr.trans (by norm_num : (1:ℝ)/2^15≤1)) hq0
  have hd : 2*q/(1-q)≤4*q := by
    apply (div_le_iff₀ (by linarith only [hhalf])).2
    linarith only [mul_le_mul_of_nonneg_left hhalf (by positivity : 0≤4*q)]
  have hdr : 2*q*r/(1-q)≤4*q := by
    apply (div_le_iff₀ (by linarith only [hhalf])).2
    linarith only [hqr,mul_le_mul_of_nonneg_left hhalf (by positivity : 0≤4*q)]
  have hzero : Layer.h0 q r ≤200*q := by
    apply (div_le_iff₀ (by linarith only [hden] : 0<1-36*q)).2
    linarith only [hqr,hdr,hq0,mul_le_mul_of_nonneg_left hden (by positivity : 0≤200*q)]
  have hb : Layer.BH r^2≤9 := by
    calc (2+r)^2 ≤ (3:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2
         _ = _ := by norm_num
  have hsum : 4*q+36*q*Layer.BH r^2+2*q/(1-q) ≤332*q := by
    linarith only [hd,mul_le_mul_of_nonneg_left hb (by positivity : 0≤36*q)]
  have hcoef : u^2*332+2*u*200 ≤ (1+u^2)*800 := by linarith only [hu1,sq_nonneg u]
  unfold Layer.zI
  linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg u),
    mul_le_mul_of_nonneg_left hzero (by positivity : 0≤2*u),mul_le_mul_of_nonneg_right hcoef hq0]

theorem c0_le {q : ℝ} (hq : q≤1/2^30) : Layer.c0 q≤5 := by
  have hd : (9:ℝ)/10≤1-q := by linarith only [hq]
  have hs : (4:ℝ)/(1-q)≤9/2 := (div_le_iff₀ (by linarith only [hd])).2 (by linarith only [hd])
  unfold Layer.c0
  linarith only [hq,hs]

theorem ranges (j : Fin 6) {p : ℕ} (hp : pieceStart (piece j)≤p) :
    1/(p:ℝ) ≤ (Q j:ℝ) ∧ 1/Real.sqrt (p:ℝ) ≤ (radius j:ℝ) := by
  have h0 := (individual_parameters _ (selected_root j)).2.2
  have hQ : 1/(p:ℝ)≤(Q j:ℝ) := by
    unfold Q; push_cast
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0<pieceStart (piece j) by omega)
    · exact_mod_cast hp
  obtain ⟨_,_,_,_,he⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast h0.trans hp)
  have hR : (Q j:ℝ)≤(radius j:ℝ)^2 := by exact_mod_cast (gates j).2.2.2.1
  have hR0 : 0≤(radius j:ℝ) := by exact_mod_cast (gates j).2.2.1
  exact ⟨hQ,(abs_le_of_sq_le_sq' (he ▸ hQ.trans hR) hR0).2⟩

theorem actual_mass (j : Fin 6) {p : ℕ} [Fact p.Prime] (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    (massFloor j:ℝ) ≤ kmass (L21.cut.halfLaw hn) (numerator (.individual (coefficient j))) := by
  let u : ℝ := coefficient j
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  obtain ⟨hu,hu1,hp0⟩ := individual_parameters _ (selected_root j)
  have hp30 := hp0.trans hp
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30)
  have hW := (weight_floor (u:=u) (by dsimp only [u]; exact_mod_cast hu) (by dsimp only [u]; exact_mod_cast hu1) hq0 hq hr0 hr).trans
    (individual_mass (p:=p) (by omega) h3 w hn (coefficient j) hu)
  have hZ : 1-767*q ≤ SpectralD.Cx.Z0 L21.cut hn := by
    simpa only [q,div_eq_mul_inv,one_mul] using L21.normalization (by omega) w hn
  have hproduct := mul_le_mul hW hZ (by dsimp only [q]; linarith only [hq]) (hW.trans' (mul_nonneg
    (by positivity) (by linarith only [hq])))
  have hqQ := (ranges j hp).1
  have h1 : 1-1600*(Q j:ℝ) ≤ (1-800*q)*(1-767*q) := by
    dsimp only [q]; nlinarith only [hqQ,hq0,sq_nonneg (1/(p:ℝ))]
  calc (massFloor j:ℝ) = (1+u^2)*(1-1600*(Q j:ℝ)) := by unfold massFloor; push_cast; rfl
       _ ≤ (1+u^2)*((1-800*q)*(1-767*q)) := mul_le_mul_of_nonneg_left h1 (by positivity)
       _ ≤ (graphLaw L21.cut.G hn).expect (individualWeight p (coefficient j))*SpectralD.Cx.Z0 L21.cut hn :=
         (mul_assoc _ _ _).symm.le.trans hproduct
       _ = _ := by rw [numerator_mass]; unfold SpectralD.Cx.Z0 weight; ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
