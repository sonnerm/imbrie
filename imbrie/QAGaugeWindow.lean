import imbrie.QAGaugeTrackRun
import imbrie.QAGaugeDepth

/-! # Interior estimates consumed by a row

The row reads fresh positive atoms, pending terms and the assignments
to tested births. Bounds outside the indicated sets are unnecessary.
The metadata may still be matched on the entire chain.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW
namespace QAGauge

def preBox (L : ℕ) (e : CD.Key) (k : ℕ) :=
  QULd.inner L (QPT2Cat.Qu e) (QULk.dK 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k)

def postBox (L : ℕ) (e : CD.Key) (k : ℕ) :=
  QULd.inner L (QPT2Cat.Qu e) (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k)

variable {L : ℕ} {κ : Type}

theorem post_pre (e : CD.Key) (k : ℕ) : postBox L e k ⊆ preBox L e k :=
  QULd.inner_anti ((QULk.dK_le_dKg _ _ _ _ _).trans (Nat.le_add_right _ _))

theorem next_post (e : CD.Key) (k : ℕ) : preBox L e (k+1) ⊆ postBox L e k := by
  apply QULd.inner_anti
  rw [QULk.dK_succ]
  omega

theorem after_post (e : CD.Key) (k : ℕ) : afterZone L e k ⊆ postBox L e k :=
  QULd.inner_anti (Nat.le_add_right _ _)

variable {Y Y' : GState L} {Wc ε us : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {tb : κ → Y.st.aIdx → ℝ} {E : I1RLDefs.LocIso (QUNear.UL L) Y Y'}
  {K U : Finset (Fin L)} {σ : QRS4C.Sec}

structure Observe (K : Finset (Fin L)) (Wc ε us : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) {Y Y' : GState L} (tb : κ → Y.st.aIdx → ℝ)
    (E : I1RLDefs.LocIso (QUNear.UL L) Y Y') : Prop where
  atom : ∀ i, I1RLDefs.aSupp Y i ⊆ K →
    ‖(Y'.st.atom (QUNear.eaU E i)).op - (Y.st.atom i).op‖ ≤
      ∑ c ∈ S, QFEcFrz.aBd Wc ε us φ Y tb c i * dv c
  pend : ∀ q : I1RLDefs.PSub (QUNear.UL L) Y, I1RLDefs.pSupp Y q.1 ⊆ K →
    ‖(Y'.st.pend.entry (E.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤
      Track.waiting Y Wc ε us S φ dv q.1

theorem Observe.of_inv (hd : ∀ c, 0 ≤ dv c)
    (h : QFEcFrz.Inv Wc ε us S φ dv σ tb E) : Observe K Wc ε us S φ dv tb E := by
  obtain ⟨_,_,_,_,_,_,ha,_,hp,ha',_,hp',_⟩ := h
  exact ⟨fun i _ => (ha i).trans (Finset.sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_right (ha' c hc i) (hd c)), fun q _ => (hp q).trans
    (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hp' c hc q) (hd c))⟩

def MotionOn (K : Finset (Fin L)) (Wc ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) {Y Y' : GState L} (E : I1RLDefs.LocIso (QUNear.UL L) Y Y') : Prop :=
  ∀ i, (Y.st.atom i).IsPos → I1RLDefs.aSupp Y i ⊆ K →
    ‖(Y'.st.atom (QUNear.eaU E i)).op - (Y.st.atom i).op‖ ≤ Track.incoming Y Wc ε us S φ dv i

theorem Observe.motion (h : Observe K Wc ε us S φ dv tb E) {i : Y.st.aIdx}
    (hp : (Y.st.atom i).IsPos)
    (hK : Y.st.part.phys (Y.st.atom i).book ⊆ I1RLDefs.kindSupp (Y.st.atom i).kind)
    (hi : I1RLDefs.aSupp Y i ⊆ K) :
    ‖(Y'.st.atom (QUNear.eaU E i)).op - (Y.st.atom i).op‖ ≤ Track.incoming Y Wc ε us S φ dv i := by
  have hn : ¬ (Y.st.atom i).IsTable := by
    obtain ⟨p,s,α,I,hp⟩ := hp
    rintro ⟨K,r,hr⟩
    rw [hp] at hr
    cases hr
  have ha := h.atom i hi
  simp only [QFEcFrz.aBd_ntab hn,I1RLDefs.aSupp,Finset.union_eq_right.2 hK] at ha
  exact ha

theorem MotionOn.pass {P P' : PX.Params} (c : QUNv.PCtx P P' Y Y')
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (hp : QUGCeJ4.PosLt Y (P.a Y.st.k)) (h : MotionOn K Wc ε us S φ dv c.e)
    {e1 : I1RLDefs.LocIso (QUNear.UL L) (FC.cpassC P Y π (QUNv.lF P Y)) (FC.cpassC P' Y' π' (QUNv.lF P' Y'))}
    {tb' : κ → (FC.cpassC P Y π (QUNv.lF P Y)).st.aIdx → ℝ}
    (he : Observe U Wc ε us S φ dv tb' e1) (hsub : U ⊆ K) :
    MotionOn U Wc ε us S φ dv (stitch (P.a Y.st.k) (QUNv.passIsoN c π π') e1) := by
  rintro (j | i) hj hu
  · have hg : ((FC.cpassC P Y π (QUNv.lF P Y)).st.atom (.inl j)).grade < P.a Y.st.k := by
      obtain ⟨p,s,α,I,hk⟩ := (show (Y.st.atom j).IsPos from hj)
      change (Y.st.atom j).grade < _
      rw [Atom.grade,hk]
      exact hp _ _ _ _ _ hk
    erw [ea_stitch,ite_eq_left hg]
    erw [QULocNF.op_atomE,QUNear.eaU_apply,QUNv.passIsoN_ea]
    exact h j hj (Finset.Subset.trans hu hsub)
  · have hsel : i.1 ∈ Weak.sel P Y.st := (Finset.mem_filter.1 i.2).1
    have hg : ¬ ((FC.cpassC P Y π (QUNv.lF P Y)).st.atom (.inr i)).grade < P.a Y.st.k :=
      not_lt.2 (WeakA.mem_selSet_of_mem_sel P hsel).1
    erw [ea_stitch,ite_eq_right hg]
    exact he.motion hj (Finset.subset_insert _ _) hu

theorem MotionOn.step {P P' : PX.Params} (hm : I1QNat.SameMeta P P') (e : I1RLDefs.LocIso (QUNear.UL L) Y Y')
    (hne : ∀ q, (Y.ori q).I.Nonempty) (hne' : ∀ q, (Y'.ori q).I.Nonempty)
    (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : I1OpStep.TIx L bs → Bool) (h : MotionOn U Wc ε us S φ dv e) (hsub : K ⊆ U) :
    MotionOn K Wc ε us S φ dv (QUNear.stepIsoU hm e hne hne' R bs tr tr' cn) := by
  rintro (j | τ) hj hu
  · exact h j.1 hj ((QRS4C.aSupp_out_inl (cn := cn) j).1.trans (hu.trans hsub))
  · obtain ⟨p,s,α,I,hk⟩ := hj
    exact absurd ((QFEgLd.outAtom_inr_kind (QUO2aRun.stepDataT P Y R bs tr) cn τ).symm.trans hk)
      (by intro he; cases he)

structure WindowOutput (T : QUNv.TwoRun L) (N : ℕ) (K U : ℕ → Finset (Fin L))
    (Wc ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (Λ : QFEcFrz.TLedg T κ) : Prop where
  start : ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y, Observe (K 0) Wc ε us S φ dv (Λ.a 0) e
  post : ∀ j < N, ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j), Observe (U j) Wc ε us S φ dv (Λ.z j) e

end QAGauge
