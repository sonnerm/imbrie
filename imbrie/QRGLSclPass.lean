import imbrie.QRGLScl
import imbrie.QPMRCPassMeas

/-!
# QRGLSclPass · proof of `QRGLScl.sclPass` (the completed pass keeps `SclRel`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX PX.PW PX.FC QPMRCPassMeas

namespace QRGLScl.PassAux

local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

variable {L : ℕ}

theorem sameMetaM_of_rq' {P₀ P : Params} (h : { P with rq := P₀.rq } = P₀) : SameMetaM P₀ P := by
  have h1 := congrArg (fun q : Params => q.s) h
  have h2 := congrArg (fun q : Params => q.a) h
  have h3 := congrArg (fun q : Params => q.Cph) h
  have h4 := congrArg (fun q : Params => q.Ksh) h
  have h5 := congrArg (fun q : Params => q.Cres) h
  have h6 := congrArg (fun q : Params => q.β) h
  have h7 := congrArg (fun q : Params => q.kc) h
  have h8 := congrArg (fun q : Params => q.δaux) h
  have h9 := congrArg (fun q : Params => q.ε) h
  have h10 := congrArg (fun q : Params => q.B) h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10⟩

theorem ofFn_pairs' {m : ℕ} {A B C D : Type} (w : Fin m → A × B) (f : A → C) (g : B → D) :
    (List.ofFn fun k => (f (w k).1, g (w k).2)) = (List.ofFn w).map fun p => (f p.1, g p.2) := by
  rw [List.map_ofFn]
  rfl

theorem comm_smul_right (A B : Op L) (c : ℂ) : PX.comm A (c • B) = c • PX.comm A B := by
  simp [PX.comm, smul_sub]

/-- The setting. -/
structure Sc {Y Y' : GState L} (t : ℝ) (e : I1QRel.RIso Y Y') (P P' : Params)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) : Prop where
  hm : SameMetaM P P'
  hv : SclVals t e
  hgd : ∀ i, π'.gd (e.eo i) = (t : ℂ) • π.gd i
  hA : ∀ i s, π'.A (e.eo i) (I1QNat.smap e.ea s) = π.A i s

variable {Y Y' : GState L} {t : ℝ} {e : I1QRel.RIso Y Y'} {P P' : Params}
  {π : I1WPass.Prim Y.st} {π' : I1WPass.Prim Y'.st}

theorem cap_eq (h : Sc t e P P' π π') (i : Y.st.ord.idx) (s : ShellIx Y.st.aIdx) :
    I1WPass.cap P' Y'.st π' (e.eo i) (I1QNat.smap e.ea s) = I1WPass.cap P Y.st π i s := by
  have hc := (facts e h.hm.sm).2.1 i
  unfold I1WPass.cap
  rw [h.hA, tM_eq e h.hm]
  simp only [hc]

theorem ahat_eq (h : Sc t e P P' π π') (i : Y.st.ord.idx) (s : ShellIx Y.st.aIdx) :
    I1WPass.Ahat P' Y'.st π' (e.eo i) (I1QNat.smap e.ea s) = I1WPass.Ahat P Y.st π i s := by
  unfold I1WPass.Ahat
  rw [cap_eq h, h.hA]

theorem aghat_eq (h : Sc t e P P' π π') (i : Y.st.ord.idx) :
    I1WPass.Aghat P' Y'.st π' (e.eo i) = I1WPass.Aghat P Y.st π i := by
  unfold I1WPass.Aghat
  symm
  exact Finset.sum_equiv (I1QNat.smapEquiv e.ea)
    (fun s => ((facts e h.hm.sm).2.2.1 i s).symm) (fun s _ => (ahat_eq h i s).symm)

theorem D_eq (h : Sc t e P P' π π') : Y'.st.D = (t : ℂ) • Y.st.D := by
  have : Y'.st.D = ∑ j, (Y'.st.atom (e.ea j)).op := by
    unfold State.D
    exact (e.ea.sum_comp fun j => (Y'.st.atom j).op).symm
  rw [this]
  simp_rw [h.hv.atom]
  rw [← Finset.smul_sum]
  rfl

theorem R_eq (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
    (hL : I1JNat.LngAgree P e.eo lng lng') (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) :
    R P' Y'.st π' lng' (e.eo i) = (t : ℂ) • R P Y.st π lng i := by
  by_cases hl : lng i
  · simp [R, hl, (hL i hi).2 hl, h.hv.ord]
  · have hl' : ¬ lng' (e.eo i) := fun h' => hl ((hL i hi).1 h')
    simp only [R, hl, hl', ite_false]
    unfold I1WPass.goff
    rw [h.hv.ord, h.hgd, aghat_eq h, D_eq h, comm_smul_right, smul_add, smul_sub]

theorem nestR_scale (h : Sc t e P P' π π') (c : ℂ) (l : List (Y.st.ord.idx × ShellIx Y.st.aIdx))
    (F : Op L) :
    QPMRCPassIso.nestR P' Y'.st π' (c • F)
      (l.map fun p => (e.eo p.1, I1QNat.smap e.ea p.2)) = c • QPMRCPassIso.nestR P Y.st π F l := by
  induction l generalizing F with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, QPMRCPassIso.nestR, List.foldl_cons] at ih ⊢
    rw [ahat_eq h, comm_smul_right]
    exact ih _

theorem sOpR_scale (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
    (hL : I1JNat.LngAgree P e.eo lng lng') (i : Y.st.ord.idx) (κ : Weak.SeedKind)
    (hs : κ ≠ Weak.SeedKind.unsel → i ∈ Weak.sel P Y.st) :
    QPMRCPassIso.sOpR P' Y'.st π' lng' (e.eo i, κ) =
      (t : ℂ) • QPMRCPassIso.sOpR P Y.st π lng (i, κ) := by
  cases κ with
  | unsel => exact h.hv.ord i
  | diag => exact h.hgd i
  | off =>
    unfold QPMRCPassIso.sOpR I1WPass.goff
    rw [h.hv.ord, h.hgd, smul_sub]
  | res => exact R_eq h hL i (hs (by simp))
  | long => exact h.hv.ord i

theorem wOpR_scale (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
    (hL : I1JNat.LngAgree P e.eo lng lng') (i : Y.st.ord.idx) (κ : Weak.SeedKind) (m : ℕ)
    (hs : κ ≠ Weak.SeedKind.unsel → i ∈ Weak.sel P Y.st)
    (l : List (Y.st.ord.idx × ShellIx Y.st.aIdx)) :
    QPMRCPassIso.wOpR P' Y'.st π' lng' (e.eo i, κ) m
      (l.map fun p => (e.eo p.1, I1QNat.smap e.ea p.2)) =
      (t : ℂ) • QPMRCPassIso.wOpR P Y.st π lng (i, κ) m l := by
  unfold QPMRCPassIso.wOpR
  rw [sOpR_scale h hL i κ hs, nestR_scale h, smul_comm]

theorem qOpR_scale (h : Sc t e P P' π π') (F : Op L) (m : ℕ)
    (l : List (Y.st.ord.idx × ShellIx Y.st.aIdx)) :
    QPMRCPassIso.qOpR P' Y'.st π' ((t : ℂ) • F) m
      (l.map fun p => (e.eo p.1, I1QNat.smap e.ea p.2)) =
      (t : ℂ) • QPMRCPassIso.qOpR P Y.st π F m l := by
  unfold QPMRCPassIso.qOpR
  rw [nestR_scale h, smul_comm]

theorem zOpR_scale (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
    (hL : I1JNat.LngAgree P e.eo lng lng') (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) (m : ℕ)
    (l : List (Y.st.ord.idx × ShellIx Y.st.aIdx)) :
    QPMRCPassIso.zOpR P' Y'.st π' lng' (e.eo i) m
      (l.map fun p => (e.eo p.1, I1QNat.smap e.ea p.2)) =
      (t : ℂ) • QPMRCPassIso.zOpR P Y.st π lng i m l := by
  unfold QPMRCPassIso.zOpR
  rw [R_eq h hL i hi, nestR_scale h, smul_comm]
  have := hL i hi
  by_cases hl : lng i
  · simp [hl, this.2 hl]
  · have hl' : ¬ lng' (e.eo i) := fun h' => hl (this.1 h')
    simp [hl, hl']

theorem short_eq (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
    (hL : I1JNat.LngAgree P e.eo lng lng') (i : Y.st.ord.idx) :
    e.eo i ∈ short P' Y'.st π' lng' ↔ i ∈ short P Y.st π lng := by
  unfold short
  rw [Finset.mem_filter, Finset.mem_filter, (facts e h.hm.sm).1 i]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hh => h2 ((hL i h1).2 hh)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hh => h2 ((hL i h1).1 hh)⟩

theorem Ahat_tot_eq (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop}
    {lng' : Y'.st.ord.idx → Prop} (hL : I1JNat.LngAgree P e.eo lng lng') :
    Ahat_tot P' Y'.st π' lng' = Ahat_tot P Y.st π lng := by
  unfold Ahat_tot
  symm
  refine Finset.sum_equiv e.eo (fun i => ?_) (fun i _ => ?_)
  · exact (short_eq h hL i).symm
  · exact (aghat_eq h i).symm

theorem S_eq' (h : SclVals t e) : (Y'.st.S : Op L) = (Y.st.S : Op L) := by
  rw [S_eq Y'.st Y.st.part.n (congrArg Partition.n e.part_eq).symm,
    S_eq Y.st Y.st.part.n rfl]
  congr 2
  funext c
  exact congrArg (fun g : unitaryGroup (Config L) ℂ => (g : Op L)) (h.gate c)

theorem U_eq (h : Sc t e P P' π π') {lng : Y.st.ord.idx → Prop}
    {lng' : Y'.st.ord.idx → Prop} (hL : I1JNat.LngAgree P e.eo lng lng') :
    ((newU P' Y'.st π' lng' : unitaryGroup (Config L) ℂ)) = newU P Y.st π lng := by
  apply Subtype.ext
  show NormedSpace.exp (gen P' Y'.st π' lng') * (Y'.st.U : Op L) =
    NormedSpace.exp (gen P Y.st π lng) * (Y.st.U : Op L)
  have : gen P' Y'.st π' lng' = gen P Y.st π lng := by
    unfold gen
    rw [S_eq' h.hv, Ahat_tot_eq h hL]
  rw [this, h.hv.U]

end QRGLScl.PassAux

namespace QRGLScl
open PassAux

theorem sclPass : SclPassStmt := by
  intro L P P' t ht hrq Y Y' e hv π π' hgd hA
  have hm : SameMetaM P P' := sameMetaM_of_rq' hrq
  have hL := I1JNat.lngAgree_F (P := P) (P' := P') e hm.sm
  have h : Sc t e P P' π π' := ⟨hm, hv, hgd, hA⟩
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hP : ∀ i ∈ Weak.sel P Y.st,
      (R P' Y'.st π' (I1JPass.IsLongF P' Y'.st) (e.eo i) ≠ 0 ↔
        R P Y.st π (I1JPass.IsLongF P Y.st) i ≠ 0) := by
    intro i hi
    rw [R_eq h hL i hi, smul_ne_zero_iff]
    simp [ht0]
  obtain ⟨r, ha, hb, hc, hd, he, hf, hg, hh, hi, hj⟩ :=
    QPMRCPassIso.passRIso e hm.sm π π' _ _ hL hP
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with j | i
    · rw [ha j]; exact hv.atom j
    · exact (hb i).1.trans (hgd i.1)
  · intro i
    rcases i with i | w
    · rw [hc i]; exact hv.ord i.1
    · refine (hd w).trans ?_
      rw [ofFn_pairs' (fun k => (w.1.2.1.2 k).1) e.eo (I1QNat.smap e.ea),
        wOpR_scale h hL _ _ _ (fun hk => QPMRCPassIso.mem_sel_of_valid w.1.2.1.1.2 hk)]
      show _ = (t : ℂ) • FC.wOp P Y.st π _ w.1
      rw [QPMRCPassIso.wOp_eq]
  · intro q
    rcases q with (q | n) | z
    · rw [he q]; exact hv.pend q
    · rcases n with i | w | w
      · refine (hf i).trans ?_
        exact R_eq h hL i.1 i.2
      · refine (hg w).trans ?_
        rw [ofFn_pairs' (fun k => (w.1.2.1.2 k).1) e.eo (I1QNat.smap e.ea),
          wOpR_scale h hL _ _ _ (fun hk => QPMRCPassIso.mem_sel_of_valid w.1.2.1.1.2 hk)]
        show _ = (t : ℂ) • FC.wOp P Y.st π _ w.1
        rw [QPMRCPassIso.wOp_eq]
      · refine (hh w).trans ?_
        rw [ofFn_pairs' (fun k => (w.2.1.2 k).1) e.eo (I1QNat.smap e.ea), hv.pend w.2.1.1,
          qOpR_scale h]
        show _ = (t : ℂ) • FC.qOp P Y.st π _ w
        rw [QPMRCPassIso.qOp_eq]
    · refine (hi z).trans ?_
      rw [ofFn_pairs' (fun k => (z.2.1.2 k).1) e.eo (I1QNat.smap e.ea),
        zOpR_scale h hL _ z.2.1.1.2.1]
      show _ = (t : ℂ) • FC.zOp P Y.st π _ z
      rw [QPMRCPassIso.zOp_eq]
  · exact fun c => (hj c).trans ((hv.gate c))
  · exact U_eq h hL
