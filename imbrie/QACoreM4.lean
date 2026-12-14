import imbrie.QARadial
import imbrie.QARay
import imbrie.QFEtAuditR6
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPRLKey
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QFEtM4

/-!
# The precise remaining scaling test for a Type I core birth

The matrix condition can be tested on one scalar difference on pairs in D*.
Both directions use the same column set. In particular one never has to
evaluate a gap test on a normalized sample outside D*.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS QPRun QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar
open I1OpStep I1OpRun I1WRun QFEtM4 QARadial

namespace QACoreM4

section Matrix

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
  {e : CD.Key} {n : ℕ} {r : RowKey''} {k : ℕ}

/-- The gap in the own-run table at the two labels of the row. -/
def lead (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : RowKey'')
    (τ : TIx L (birthsAt (decH r.1.1) k)) (x : coords e → ℝ) : ℝ :=
  QUCore.lamD F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k τ

theorem necessary {τ : TIx L (birthsAt (decH r.1.1) k)} {D : Set (coords e → ℝ)}
    {S : Finset (coords e)} (h : QFEtR6Frz.CoreM4Out F par' γ L e n r τ D S) :
    QARay.OnRays S D (lead F par' γ e r τ) := by
  obtain ⟨M, rfl, _, hM⟩ := h
  intro x hx u hu hy
  unfold lead
  rw [← hM _ hy, ← hM _ hx, hom_eig M.S M.K M.K_herm M.K_hom M.ia M.ib x u hu]

/-- The raw birth matrix already realizes the desired scalar gap. -/
theorem gap_eq (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key)
    (r : RowKey'') (τ : TIx L (birthsAt (decH r.1.1) k)) (x : coords e → ℝ) :
    eigΛ (fun z => QUDRBirth.reidx (QUDRBirth.birthSlice F par' γ L e r.1 k
        (qOf r τ) (ycOf r τ) z))
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm (zaOf r τ))
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm (zbOf r τ)) x =
      lead F par' γ e r τ x := by
  have hA := herm (F := F) (par' := par') (γ := γ) τ x
  have hA' : (BHFibers.slice (clip L (qOf r τ).2.1)
      (birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r.1 k x) (qOf r τ).1 (qOf r τ).2.1)
      (I1WRun.ctxOut (clip L (qOf r τ).2.1) (clip L (qOf r τ).2.2) (ycOf r τ))).IsHermitian := hA
  unfold lead eigΛ
  rw [QUCore.lamD_own, ← QUDRBirth.eigenvalues_eq_lam hA (zaOf r τ),
    ← QUDRBirth.eigenvalues_eq_lam hA (zbOf r τ)]
  unfold I1WRun.lam
  rw [dite_eq_left hA']
  rfl

/-- Supply M4 at the coordinates of the radius from scaling of this gap
alone on pairs in the row domain. -/
theorem of_inside
    (τ : TIx L (birthsAt (decH r.1.1) k))
    (hz : zaOf r τ ≠ zbOf r τ)
    (hd : (QCDom.DStar F par' γ L e n r).Nonempty)
    (ht : ∀ x ∈ QCDom.DStar F par' γ L e n r,
      QUGCbStmt.Tested F γ L e r.1 x k (qOf r τ))
    (ha : (F.P γ).a (k + 1) = F.par.a (k + 1))
    (hm : F.bp.κB * ((F.P γ).a (k + 1) : ℝ) ≤ F.bp.κB * n / F.par.qm)
    (hs : QARay.OnRays (columns e (boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2))
      (QCDom.DStar F par' γ L e n r) (lead F par' γ e r τ)) :
    QFEtR6Frz.CoreM4Out F par' γ L e n r τ (QCDom.DStar F par' γ L e n r)
      (columns e (boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2)) := by
  let Q := boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2
  let D := QCDom.DStar F par' γ L e n r
  let N := QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ)
  let K := fun x => QUDRBirth.reidx (QUDRBirth.birthSlice F par' γ L e r.1 k (qOf r τ) (ycOf r τ) x)
  let a := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (zaOf r τ)
  let b := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (zbOf r τ)
  obtain ⟨x₀, hx₀⟩ := hd
  have hQ : Q.sites ⊆ QPT1Def.resBox e := (ht x₀ hx₀).2.2
  have R : QUDRBirth.BirthRun F par' γ L e n r.1 D k (qOf r τ) (ycOf r τ) :=
    ⟨fun _ hx => (QCDom.dStar_sub _ _ _ _ _ _ _ hx).1, List.get_mem _ _, τ.2,
      fun x hx => QFEtM4.box_of_tested (ht x hx)⟩
  have hp : ∀ x ∈ D, 0 < N x := fun x hx => radius_pos hx (ht x hx)
  have hn : ∀ x, ∀ u : ℝ, 0 < u → N (dil (columns e Q) u x) = u * N x := by
    intro x u hu
    unfold N
    rw [birthRad_eq, birthRad_eq]
    exact radius_dil hQ x hu.le
  have hK : ∀ x ∈ D, (K x).IsHermitian :=
    fun x _ => QUDRBirth.reidx_herm (herm τ x)
  have hab : a ≠ b := fun hh =>
    hz ((Fintype.equivOfCardEq _).symm.injective hh)
  have he : eigΛ K a b = lead F par' γ e r τ := funext (gap_eq F par' γ e r τ)
  have hray : QARay.OnRays (columns e Q) D (eigΛ K a b) := by rw [he]; exact hs
  have hg : ∀ x ∈ D, N x * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k+1) : ℝ)) ≤
      |eigΛ K a b x| := fun _ hx => R.gap hx a b hab
  obtain ⟨A, hA, hhom, heq, hg'⟩ := QARay.extend hK hp hn hray hg
  refine ⟨⟨columns e Q, columns_nonempty hQ, (F.P γ).a (k+1), hm, _, A, hA, hhom, a, b, N,
    fun x hx => (hp x hx).le, ?_, fun x hx _ => hg' x hx⟩, rfl, ha, ?_⟩
  · intro x _ c hc
    unfold N
    rw [birthRad_eq]
    exact coord_le e Q x hc
  · exact fun x hx => (heq x hx).trans (congrFun he x)

/-- The single-core case. -/
theorem of_tested (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    (τ : TIx L (birthsAt (decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (tB τ) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hd : (QCDom.DStar F par' γ L e n r).Nonempty)
    (ht : ∀ x ∈ QCDom.DStar F par' γ L e n r,
      QUGCbStmt.Tested F γ L e r.1 x k (qOf r τ))
    (ha : (F.P γ).a (k + 1) = F.par.a (k + 1))
    (hm : F.bp.κB * ((F.P γ).a (k + 1) : ℝ) ≤ F.bp.κB * n / F.par.qm)
    (hs : QARay.OnRays (columns e (boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2))
      (QCDom.DStar F par' γ L e n r) (lead F par' γ e r τ)) :
    QFEtR6Frz.CoreM4Out F par' γ L e n r τ (QCDom.DStar F par' γ L e n r)
      (columns e (boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2)) :=
  of_inside τ (inside_ne hr τ hoff) hd ht ha hm hs

end Matrix

section Rows
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

/-- Equivalence at a canonical core row with nonempty domain. -/
theorem iff_onRays (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hd : (QCDom.DStar F₀ p₀ γ L e n r).Nonempty)
    (hk : k < jOf (F₀).par e) (τ : TIx L (birthsAt (decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (tB τ) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hlast : ∀ k', k < k' → k' < jOf (F₀).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ)) (clip L b'.2.1)) :
    let S := columns e (boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (qOf r τ).2.2)
    QFEtR6Frz.CoreM4Out F₀ p₀ γ L e n r τ (QCDom.DStar F₀ p₀ γ L e n r) S ↔
      QARay.OnRays S (QCDom.DStar F₀ p₀ γ L e n r) (lead F₀ p₀ γ e r τ) :=
  ⟨necessary, of_tested hr τ hoff hd
    (QFEtAuditR6.htest_of_strip hs hγ hr hk τ hoff (distinct hr) hlast) rfl (tag_le hr hk)⟩

end Rows

end QACoreM4
