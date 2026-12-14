import imbrie.QALocalKCore
import imbrie.QAGaugeGateStock
import imbrie.QALocalRegion
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QPConstExRule
import imbrie.QPConstExGeom
import imbrie.QPConstExCI
import imbrie.QFEcHr

/-! # Table inventory within a tested guard
At each preceding pass we restrict the physical inventory to the same
guard. Nesting ensures that the roster comparison remains valid. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPT1Price QPRLT1 I1RLDefs I1OpStep QPConstEx QPConstExCI

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "V₀" => windows Crec P L e
local notation "T₂" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => epsOf γ

theorem table_sample (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (x y : coords e → ℝ) (hk : k < J₀)
    {U : Finset (Fin L)} (hne : U.Nonempty) (hu : U ⊆ V₀ k) {p : ℕ} (hp : aT (k+1) ≤ p) :
    ((alignedT Crec P γ L e n r x y)).W.P.b (((alignedT Crec P γ L e n r x y)).zA k).st.k ≤ 2*p ∧
      ∃ Z : GState L, QAGauge.Inventory Z.st U (2*p) CresT (32*DsT) ∧ Nonempty (LocIso U (((alignedT Crec P γ L e n r x y)).zA k) Z) := by
  obtain ⟨ω,j,hW,_,hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hj : J₀ = j := jOf_eq hW.2.2.2.2.1
  subst j
  have ht := QUZi.ivmidZ_F3Bg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  obtain ⟨e1,_⟩ := ht.2.1 k (Nat.lt_succ_of_lt hk)
  have hl := QUDRFin.legal_F3g P QUConst.qStar hγ
  let D := (F₀).D L
  let x₀ := QPT2Moment.sample (coords e) ω
  obtain ⟨b⟩ := QUZx.sameRoster_passD (par' := p₀) (r := r.1) hl D D x x₀ k
  have hs := QULe.sameRoster_run (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (ofBox e x₀)) (D := D)
    (ω := ofBox e x₀) (o := 0)
    (Y0 := FC.fstartY ((F₀).Pr γ (ofBox e x₀)) ((F₀).n γ) (maskL e r.1) (ofBox e x₀) 0 L ((F₀).plus L))
    (F0 := I1Geom.reg0) (H := decH r.1.1) rfl (decH_sorted r.1.1)
    (PX.SJ.withRq_valid (F₀).bp ((F₀).P γ) (ofBox e x₀) 0 hl.valid)
    (QULh.minv_start hl (ofBox e x₀) (maskL e r.1) (ofBox e x₀) 0 ((F₀).plus L)).pendGF k
  obtain ⟨_,⟨b'⟩⟩ := hs

  let Z := I1JPass.gpassF ((F₀).Pr γ ω) (QULi.fW F₀ γ L ω (SB.mask ((F₀).n γ) ω) (QPD4.hR F₀ γ ω L J₀) k)
  have hZ : LocIso U (((alignedT Crec P γ L e n r x y)).zA k) Z := by
    change LocIso U (((QARoster.pair F₀ p₀ γ L e r.1 x y)).zA k) Z
    unfold QUNv.TwoRun.zA
    rw [own]
    rw [window_step hk] at hu
    exact (LocIso.ofRIso b U).trans ((LocIso.ofRIso b' U).trans (e1.mono hu).symm)
  have he : Z.st = QAGauge.Physical F₀ γ ω k :=
    QAGauge.physical_full (T := T₂) hl (T₂).fp.ϑ_one (QPConstEx.τT_pos P.densityBound) hW.1 L J₀ k hk.le
  have ha : ((F₀).P γ).a (k+2) ≤ 2*p := (hl.valid.a_double (k+1)).trans (Nat.mul_le_mul_left 2 hp)
  refine ⟨?_,Z,?_,⟨hZ⟩⟩
  · change ((F₀).P γ).b (((alignedT Crec P γ L e n r x y)).zA k).st.k ≤ _
    rw [← hZ.k_eq,he]
    have hc : (QAGauge.Physical F₀ γ ω (L := L) k).k = k+1 := QPKeys.clock F₀ γ ω L k
    rw [hc]
    exact ha
  · rw [he]
    have hL' : 0 < L := by
      obtain ⟨z,_⟩ := hne
      exact (Nat.zero_le z.val).trans_lt z.isLt
    exact QAGauge.physical_inventory (F := F₀) hl hW.1 hL' U k ha one_le_DsT (QAGauge.dprev_bound P QUConst.qStar hγ)


theorem table_inside (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (x y : coords e → ℝ) (hk : k < J₀)
    (ν : TIx L (((alignedT Crec P γ L e n r x y)).bs k)) (hc : clip L (I1VCompose.tS ν) ⊆ V₀ k) :
    QULe.AsgInM ((alignedT Crec P γ L e n r x y)).W.P (clip L (I1VCompose.tS ν)) (((alignedT Crec P γ L e n r x y)).zA k) (tC ν) (tB ν) := by
  change QULe.AsgInM ((QARoster.pair F₀ p₀ γ L e r.1 x y)).W.P _ (((QARoster.pair F₀ p₀ γ L e r.1 x y)).zA k) _ _
  unfold QUNv.TwoRun.zA
  rw [own]
  exact (table_asg hγ hr x hk).asg _ (List.get_mem _ ν.1) ν.2 hc

theorem table_zone (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (y : coords e → ℝ)
    (hk : k < J₀) (ν : TIx L (((alignedT Crec P γ L e n r x y)).bs k)) :
    aSupp (((alignedT Crec P γ L e n r x y)).rA (k+1)).Y (.inr ν) = clip L (I1VCompose.tS ν) := by
  have h := region (y := y) hs hγ hr hx
  exact QAGauge.table_support ((alignedT Crec P γ L e n r x y)).W.P (((alignedT Crec P γ L e n r x y)).zA k) (((alignedT Crec P γ L e n r x y)).reg k) (((alignedT Crec P γ L e n r x y)).bs k)
    (((alignedT Crec P γ L e n r x y)).tA k) (((alignedT Crec P γ L e n r x y)).cnj k) ν (h.cell k hk ν)
    (clip_mono ((h.guard k hk).BS _ (List.get_mem _ ν.1)))

theorem table_stock (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (y : coords e → ℝ)
    {j : ℕ} (hj : j < J₀) (ν : TIx L (((alignedT Crec P γ L e n r x y)).bs j)) (hc : clip L (I1VCompose.tS ν) ⊆ V₀ j)
    {A u : ℕ → ℝ} (hA : ∀ m ≤ j, 1 ≤ A (m+1)) (ha : Monotone A)
    (hu : ∀ m ≤ j, 93 ≤ u (m+1)) (hu' : Antitone u)
    {κ : Type} (φ : κ → Fin L → ℝ) :
    QAGauge.Triangle.Stock (alignedT Crec P γ L e n r x y) A u (A (j+1)) ε₀ (u (j+1)) φ (j+1) (aT (j+1)) (clip L (I1VCompose.tS ν)) := by
  let T := (alignedT Crec P γ L e n r x y)
  let U := clip L (I1VCompose.tS ν)
  let p := aT (j+1)
  have h := region (y := y) hs hγ hr hx
  have hn : U.Nonempty := ν.2.mono (clip_mono ((h.guard j hj).BS _ (List.get_mem _ ν.1)))
  have hsub : ∀ m ≤ j, U ⊆ V₀ m := by
    intro m hm
    refine hc.trans ?_
    have hmono : ∀ i, m ≤ i → i ≤ J₀ → V₀ i ⊆ V₀ m := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => Finset.Subset.refl _
      | succ i _ ih => exact fun h' => (h.nested i h').trans (ih (by omega))
    exact hmono j hm hj.le
  have hf : QAGauge.LocalFloor T U (j+1) := by
    intro m hm τ hτ
    have hk : m < J₀ := by omega
    have hz := table_zone hs hγ hr hx y hk τ
    have hc' := hz.symm.subset.trans ((show aSupp (T.rA (m+1)).Y (.inr τ) ⊆ U from hτ).trans (hsub m (by omega)))
    exact QAGauge.floorAt T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m) (T.cnj m) τ
      (h.cell m hk τ) (table_inside hγ hr x y hk τ hc')
  obtain ⟨ω,j₀,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hu'len : U.card ≤ 216 * p := (QULk.card_clip_le _).trans
    ((QUZi.glen_loc hW j ν).trans_eq (QULd.gk_parT j))
  have he : 0 < ε₀ := epsOf_pos hγ.1
  have hle : ε₀ ≤ 1 := (QXFinal.eps_X hγ).2
  have hsm := QAGauge.raw_small (Crec := Crec) P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ
  have hwt : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
  have hrate : 0 ≤ u (j+1) := le_trans (by norm_num) (hu j le_rfl)
  have hR : ∀ i < j+1, 0 ≤ A (i+1) ∧ A (i+1) ≤ A (j+1) ∧ u (j+1) ≤ u (i+1) :=
    fun i hi => ⟨zero_le_one.trans (hA i (by omega)),ha hi,hu' hi⟩
  refine ⟨he,hle,hwt,hrate,hR,?_,?_⟩
  · intro k hk
    have hkn : k ≤ p := hk.trans (aT_strictMono.id_le _)
    refine (QAGauge.raw_cost (t := T) (V := U) (N := k) (A := 2*p)
      (C := CresT) (D := 32*DsT) (fun m hm => hf m (hm.trans_le hk)) ?_).trans
      (QAGauge.raw_cost_bound (by linarith [CresT_ge_two]) (by linarith [one_le_DsT]) he hsm hkn hu'len)
    intro m hm
    exact table_sample hγ hr x y (by omega) hn (hsub m (by omega)) (aT_strictMono.monotone (by omega))
  · intro k hk c i hi
    have ht := QFEcHr.ledAR_le T (fun m => A (m+1)) (fun m => u (m+1)) (A (j+1)) (u (j+1)) ε₀ φ
      he hle k (fun _ hm => hR _ (hm.trans_le hk)) c i
    exact ht.trans (QAGauge.raw_bounds (t := T) (V := U) (N := k) (fun m hm => hf m (hm.trans_le hk))
      hwt he hle hrate φ c (.inl i) hi)

end QAProtected.Local
