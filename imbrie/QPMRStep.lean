import imbrie.QPMR
import imbrie.QUGaugeBorel
import imbrie.I1QRel
import imbrie.I1QOver
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.I1QStep

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUGaugeBorel QPMR I1QRel I1QOver I1QNat I1OpStep

namespace QPMRStep

variable {L : ℕ}

section Iso
variable {Pt : Partition L} {P P' : PX.Params} {W W' : GOver L Pt} (D : Diag L)
  (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R' : PP.Reg)

theorem sRet_eq (e : RIsoO W W') (o : W.gs.geo.oIdx) :
    sRet W'.gs bs (e.eg o) = sRet W.gs bs o := by
  unfold sRet
  rw [e.glive, e.gI]

theorem asgA_eq (e : RIsoO W W') (j : W.gs.st.aIdx) :
    (stepStrong P' D W'.gs R' bs).asgA (e.ea j) = (stepStrong P D W.gs R' bs).asgA j := by
  have hp : (fun τ : TIx L bs => AsgAtom W'.gs (tB τ) (e.ea j)) =
      (fun τ : TIx L bs => AsgAtom W.gs (tB τ) j) :=
    funext fun τ => propext (I1QStep.asgAtom_iff e _ j)
  show (if h : ∃ τ : TIx L bs, AsgAtom W'.gs (tB τ) (e.ea j) then
      some (Classical.choose h) else none) =
    (if h : ∃ τ : TIx L bs, AsgAtom W.gs (tB τ) j then some (Classical.choose h) else none)
  simp only [hp]

theorem asgQ_eq (e : RIsoO W W') (hm : SameMeta P P') (q : W.gs.st.pend.idx) :
    (stepStrong P' D W'.gs R' bs).asgQ (e.ep q) = (stepStrong P D W.gs R' bs).asgQ q := by
  have hp : (fun τ : TIx L bs => AsgPend P' W'.gs (tC τ) (e.ep q)) =
      (fun τ : TIx L bs => AsgPend P W.gs (tC τ) q) :=
    funext fun τ => propext (I1QStep.asgPend_iff e hm _ q)
  show (if h : ∃ τ : TIx L bs, AsgPend P' W'.gs (tC τ) (e.ep q) then
      some (Classical.choose h) else none) =
    (if h : ∃ τ : TIx L bs, AsgPend P W.gs (tC τ) q then some (Classical.choose h) else none)
  simp only [hp]

theorem rel_eq (e : RIsoO W W') (hm : SameMeta P P') (q : W.gs.st.pend.idx) :
    (stepData P' D W'.gs R' bs).rel (e.ep q) = (stepData P D W.gs R' bs).rel q := by
  show (decide (P'.b W'.gs.st.k ≤ (W'.gs.st.pend.entry (e.ep q)).grade) &&
      sRet W'.gs bs (W'.gs.orig (e.ep q))) =
    (decide (P.b W.gs.st.k ≤ (W.gs.st.pend.entry q).grade) && sRet W.gs bs (W.gs.orig q))
  rw [e.orig, sRet_eq bs e, hm.b, e.k, e.pgr]

/-- The state after the step, on the partition of `R'`. -/
def stepO (P : PX.Params) (W : GOver L Pt) : GOver L (sPart L R') :=
  GOver.of (stepData P D W.gs R' bs).out

def eAsgA (e : RIsoO W W') :
    {j // (stepData P D W.gs R' bs).asgA j = none} ≃
      {j // (stepData P' D W'.gs R' bs).asgA j = none} :=
  Equiv.subtypeEquiv e.ea fun j => by
    have h : (stepStrong P' D W'.gs R' bs).asgA (e.ea j) = (stepStrong P D W.gs R' bs).asgA j :=
      asgA_eq D bs R' e j
    exact ⟨fun h0 => h.trans h0, fun h0 => h.symm.trans h0⟩

def eRel (e : RIsoO W W') (hm : SameMeta P P') :
    (stepData P D W.gs R' bs).Rel ≃ (stepData P' D W'.gs R' bs).Rel :=
  Equiv.subtypeEquiv e.ep fun q => by
    have hq : (stepStrong P' D W'.gs R' bs).asgQ (e.ep q) =
        (stepStrong P D W.gs R' bs).asgQ q := asgQ_eq D bs R' e hm q
    have hr := rel_eq D bs R' e hm q
    exact ⟨fun h0 => ⟨hq.trans h0.1, hr.trans h0.2⟩, fun h0 => ⟨hq.symm.trans h0.1, hr.symm.trans h0.2⟩⟩

def eStay (e : RIsoO W W') (hm : SameMeta P P') :
    (stepData P D W.gs R' bs).Stay ≃ (stepData P' D W'.gs R' bs).Stay :=
  Equiv.subtypeEquiv e.ep fun q => by
    have hq : (stepStrong P' D W'.gs R' bs).asgQ (e.ep q) =
        (stepStrong P D W.gs R' bs).asgQ q := asgQ_eq D bs R' e hm q
    have hr := rel_eq D bs R' e hm q
    exact ⟨fun h0 => ⟨hq.trans h0.1, hr.trans h0.2⟩, fun h0 => ⟨hq.symm.trans h0.1, hr.symm.trans h0.2⟩⟩

def stepIsoO (e : RIsoO W W') (hm : SameMeta P P') :
    RIsoO (stepO D bs R' P W) (stepO D bs R' P' W') where
  ea := Equiv.sumCongr (eAsgA D bs R' e) (Equiv.refl _)
  eo := Equiv.sumCongr e.eo (eRel D bs R' e hm)
  ep := eStay D bs R' e hm
  eg := e.eg
  k := congrArg (· + 1) e.k
  isPart := (rfl : _ = flagOf L R'.cells (sPart L R')).trans rfl
  plus := e.plus
  akind := by
    rintro (j | τ)
    · exact e.akind j.1
    · exact (rfl : _ = AtomKind.table (clip L (tB τ)) 0).trans rfl
  abook := by
    rintro (j | τ)
    · exact congrArg (Pt.rebook (sPart L R')) (e.abook j.1)
    · exact (rfl : _ = {sCell R' bs τ}).trans rfl
  ogr := by
    rintro (i | q)
    · exact e.ogr i
    · exact e.pgr q.1
  oan := by
    rintro (i | q)
    · exact e.oan i
    · exact e.pan q.1
  owt := by
    rintro (i | q)
    · exact e.owt i
    · exact e.pwt q.1
  obk := by
    rintro (i | q)
    · exact congrArg (Pt.rebook (sPart L R')) (e.obk i)
    · exact congrArg (Pt.rebook (sPart L R')) (e.pbs q.1)
  pgr q := e.pgr q.1
  pan q := e.pan q.1
  pwt q := e.pwt q.1
  pbk q := congrArg (Pt.rebook (sPart L R')) (e.pbk q.1)
  pbs q := congrArg (Pt.rebook (sPart L R')) (e.pbs q.1)
  Npos := e.Npos
  Nres := e.Nres
  gI r := e.gI r
  gn r := e.gn r
  glive r := congrArg₂ (fun a b => a && !b) (e.glive r) (sRet_eq bs e r)
  orig q := e.orig q.1

end Iso

section OutLemmas
variable {Z : GState L} (g : GData Z)

theorem out_atom_inl_op (j : {j // g.asgA j = none}) :
    (g.out.st.atom (Sum.inl j : {j // g.asgA j = none} ⊕ g.tIdx)).op = (Z.st.atom j.1).op := rfl

theorem out_atom_inl_kρ (j : {j // g.asgA j = none}) :
    kρ (g.out.st.atom (Sum.inl j : {j // g.asgA j = none} ⊕ g.tIdx)).kind =
      kρ (Z.st.atom j.1).kind := rfl

theorem out_atom_inr_op (τ : g.tIdx) :
    (g.out.st.atom (Sum.inr τ : {j // g.asgA j = none} ⊕ g.tIdx)).op =
      g.toStrongData.Ftab τ := rfl

theorem out_atom_inr_kρ (τ : g.tIdx) :
    kρ (g.out.st.atom (Sum.inr τ : {j // g.asgA j = none} ⊕ g.tIdx)).kind =
      g.toStrongData.rho τ := rfl

theorem out_ord_inl_op (i : Z.st.ord.idx) :
    (g.out.st.ord.entry (Sum.inl i : Z.st.ord.idx ⊕ g.Rel)).op =
      (g.Tall : Op L) * (Z.st.ord.entry i).op * star (g.Tall : Op L) := rfl

theorem out_ord_inr_op (q : g.Rel) :
    (g.out.st.ord.entry (Sum.inr q : Z.st.ord.idx ⊕ g.Rel)).op =
      (g.Tall : Op L) * (Z.st.pend.entry q.1).op * star (g.Tall : Op L) := rfl

theorem out_pend_op (q : g.Stay) :
    (g.out.st.pend.entry q).op =
      (g.Tall : Op L) * (Z.st.pend.entry q.1).op * star (g.Tall : Op L) := rfl

end OutLemmas

section Ren
variable (P P' : PX.Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R' : PP.Reg)

theorem exists_over' {Y Y' : GState L} (e : RIso Y Y') :
    ∃ W' : GOver L Y.st.part, W'.gs = Y' ∧ ∃ x : RIsoO (GOver.of Y) W',
      HEq x.ea e.ea ∧ HEq x.eo e.eo ∧ HEq x.ep e.ep := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, hx1, hx2, hx3, -⟩ := RIso.exists_toO (W := GOver.of Y) (W' := W') e
  exact ⟨W', rfl, x, heq_of_eq hx1, heq_of_eq hx2, heq_of_eq hx3⟩

/-- What the renaming `f` of the outputs does to the indices. -/
def Ren {Y Y' : GState L} (ea : Y.st.aIdx ≃ Y'.st.aIdx) (eo : Y.st.ord.idx ≃ Y'.st.ord.idx)
    (ep : Y.st.pend.idx ≃ Y'.st.pend.idx)
    (f : RIso (stepData P D Y R' bs).out (stepData P' D Y' R' bs).out) : Prop :=
  (∀ j, (stepData P' D Y' R' bs).asgA (ea j) = (stepData P D Y R' bs).asgA j) ∧
  (∀ q, (stepData P' D Y' R' bs).asgQ (ep q) = (stepData P D Y R' bs).asgQ q) ∧
  (∀ q, (stepData P' D Y' R' bs).rel (ep q) = (stepData P D Y R' bs).rel q) ∧
  (∀ j, I1ZDefs.eraseρ (Y'.st.atom (ea j)).kind = I1ZDefs.eraseρ (Y.st.atom j).kind) ∧
  (∀ j (h : (stepData P D Y R' bs).asgA j = none), ∃ h',
    f.ea (Sum.inl ⟨j, h⟩ : {j // (stepData P D Y R' bs).asgA j = none} ⊕ TIx L bs) =
      (Sum.inl ⟨ea j, h'⟩ : {j // (stepData P' D Y' R' bs).asgA j = none} ⊕ TIx L bs)) ∧
  (∀ τ : TIx L bs, f.ea (Sum.inr τ : {j // (stepData P D Y R' bs).asgA j = none} ⊕ TIx L bs) =
      (Sum.inr τ : {j // (stepData P' D Y' R' bs).asgA j = none} ⊕ TIx L bs)) ∧
  (∀ i, f.eo (Sum.inl i : Y.st.ord.idx ⊕ (stepData P D Y R' bs).Rel) =
      (Sum.inl (eo i) : Y'.st.ord.idx ⊕ (stepData P' D Y' R' bs).Rel)) ∧
  (∀ q (h : (stepData P D Y R' bs).asgQ q = none ∧ (stepData P D Y R' bs).rel q = true), ∃ h',
    f.eo (Sum.inr ⟨q, h⟩ : Y.st.ord.idx ⊕ (stepData P D Y R' bs).Rel) =
      (Sum.inr ⟨ep q, h'⟩ : Y'.st.ord.idx ⊕ (stepData P' D Y' R' bs).Rel)) ∧
  (∀ q (h : (stepData P D Y R' bs).asgQ q = none ∧ (stepData P D Y R' bs).rel q = false), ∃ h',
    f.ep (⟨q, h⟩ : (stepData P D Y R' bs).Stay) = (⟨ep q, h'⟩ : (stepData P' D Y' R' bs).Stay))

theorem step_iso_O {Pt : Partition L} {W W' : GOver L Pt} (y : RIsoO W W') (hm : SameMeta P P') :
    ∃ f : RIso (stepData P D W.gs R' bs).out (stepData P' D W'.gs R' bs).out,
      Ren P P' D bs R' y.ea y.eo y.ep f :=
  ⟨(stepIsoO D bs R' y hm).toRIso, asgA_eq D bs R' y, asgQ_eq D bs R' y hm, rel_eq D bs R' y hm,
    y.akind, fun _ _ => ⟨_, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ => ⟨_, rfl⟩,
    fun _ _ => ⟨_, rfl⟩⟩

theorem step_iso {Y Y' : GState L} (e : RIso Y Y') (hm : SameMeta P P') :
    ∃ f : RIso (stepData P D Y R' bs).out (stepData P' D Y' R' bs).out,
      Ren P P' D bs R' e.ea e.eo e.ep f := by
  obtain ⟨W', rfl, y, h1, h2, h3⟩ := exists_over' e
  obtain ⟨f, hf⟩ := step_iso_O P P' D bs R' y hm
  exact ⟨f, by rw [← eq_of_heq h1, ← eq_of_heq h2, ← eq_of_heq h3]; exact hf⟩

theorem atab_re {Y Y' : GState L} {ea : Y.st.aIdx ≃ Y'.st.aIdx} {eo : Y.st.ord.idx ≃ Y'.st.ord.idx}
    {ep : Y.st.pend.idx ≃ Y'.st.pend.idx}
    {f : RIso (stepData P D Y R' bs).out (stepData P' D Y' R' bs).out}
    (h : Ren P P' D bs R' ea eo ep f) (τ : TIx L bs) :
    (stepData P' D Y' R' bs).toStrongData.Atab τ =
      (∑ j ∈ Finset.univ.filter (fun j => (stepData P D Y R' bs).asgA j = some τ),
          (Y'.st.atom (ea j)).op) +
        ∑' q, if (stepData P D Y R' bs).asgQ q = some τ then (Y'.st.pend.entry (ep q)).op
          else 0 := by
  have hst : ∀ j, ((stepData P D Y R' bs).asgA j = some τ) ↔
      ((stepData P' D Y' R' bs).asgA (ea j) = some τ) := fun j => ⟨fun x => (h.1 j).trans x, fun x => (h.1 j).symm.trans x⟩
  unfold StrongData.Atab
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine (ea.sum_comp _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact if_congr (hst j).symm rfl rfl
  · exact (ep.tsum_eq _).symm.trans (tsum_congr fun q => by simp only [h.2.1 q]; rfl)

theorem rho_re {Y Y' : GState L} {ea : Y.st.aIdx ≃ Y'.st.aIdx} {eo : Y.st.ord.idx ≃ Y'.st.ord.idx}
    {ep : Y.st.pend.idx ≃ Y'.st.pend.idx}
    {f : RIso (stepData P D Y R' bs).out (stepData P' D Y' R' bs).out}
    (h : Ren P P' D bs R' ea eo ep f) (τ : TIx L bs) :
    (stepData P' D Y' R' bs).toStrongData.rho τ =
      (∑ j ∈ Finset.univ.filter (fun j => (stepData P D Y R' bs).asgA j = some τ),
          (Y'.st.atom (ea j)).raw) +
        ∑' q, if (stepData P D Y R' bs).asgQ q = some τ then ‖(Y'.st.pend.entry (ep q)).op‖
          else 0 := by
  have hst : ∀ j, ((stepData P D Y R' bs).asgA j = some τ) ↔
      ((stepData P' D Y' R' bs).asgA (ea j) = some τ) := fun j => ⟨fun x => (h.1 j).trans x, fun x => (h.1 j).symm.trans x⟩
  unfold StrongData.rho
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine (ea.sum_comp _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact if_congr (hst j).symm rfl rfl
  · exact (ep.tsum_eq _).symm.trans (tsum_congr fun q => by simp only [h.2.1 q]; rfl)

theorem oldGates_re {Y Y' : GState L} (e : RIso Y Y') (c' : Fin (sPart L R').n) :
    (stepData P' D Y' R' bs).toStrongData.oldGates c' =
      (((List.finRange Y.st.part.n).filter fun c => Y.st.part.cell c ⊆ (sPart L R').cell c').map
        fun c => Y'.st.gate (cellE e c)).prod := by
  obtain ⟨W', rfl, y, -⟩ := exists_over' e
  rfl

theorem raw_eq {n m : ℕ} (d : Atom L n) (d₀ : Atom L m) (h : I1ZDefs.eraseρ d.kind = I1ZDefs.eraseρ d₀.kind) :
    ((∃ K ρ, d₀.kind = .table K ρ) → d.raw = kρ d.kind) ∧
      ((¬ ∃ K ρ, d₀.kind = .table K ρ) → d.raw = ‖d.op‖) := by
  rcases d with ⟨op, k, b⟩
  rcases d₀ with ⟨op₀, k₀, b₀⟩
  dsimp only at h ⊢
  cases k <;> cases k₀ <;> simp_all [I1ZDefs.eraseρ, kρ, Atom.raw]

end Ren

section Meas
variable {Ω : Type} [MeasurableSpace Ω]

theorem emeas_finset_sum {ι κ μ : Type*} (s : Finset ι) {f : ι → Ω → Matrix κ μ ℂ}
    (hf : ∀ i ∈ s, EMeas (f i)) : EMeas fun ω => ∑ i ∈ s, f i ω := fun a b => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun i hi => hf i hi a b

theorem emeas_unitary_prod {β : Type*} (l : List β) (f : β → Ω → unitaryGroup (Config L) ℂ)
    (hf : ∀ b ∈ l, EMeas fun ω => (f b ω : Op L)) :
    EMeas fun ω => (((l.map fun b => f b ω).prod : unitaryGroup (Config L) ℂ) : Op L) := by
  induction l with
  | nil => simpa using emeas_const (Ω := Ω) (1 : Op L)
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]
    exact (hf b (by simp)).mul (ih fun c hc => hf c (List.mem_cons_of_mem _ hc))

variable {T : Set Ω} {Z : Ω → GState L} {P₀ : PX.Params} {P : Ω → PX.Params} {D : Diag L}
  {bs : List (PP.Iv × PP.Iv × PP.Iv)} {R' : PP.Reg}

theorem emeas_T (hT : TsumStmt) (hBO : BirthOpStmt L) (hrq : RqVar P₀ P) (hD : DBorel D)
    (p : Pres T Z) (c' : Fin (sPart L R').n) :
    EMeas fun x : T => (((stepStrong (P x) D (Z x) R' bs).T c' : unitaryGroup (Config L) ℂ) : Op L) := by
  by_cases h : ∃ τ : TIx L bs, sCell R' bs τ = c'
  · have : (fun x : T => (((stepStrong (P x) D (Z x) R' bs).T c' : unitaryGroup (Config L) ℂ) : Op L)) =
        fun x : T => (sRot (P x) D (Z x) (tC (Classical.choose h)) (tB (Classical.choose h)) :
          Op L) := funext fun x => by
      simp only [stepStrong, dite_eq_left h]
    rw [this]
    exact hD (clip L (tB (Classical.choose h))) _
      (hBO hT T Z P₀ P hrq p (tC (Classical.choose h)) (tB (Classical.choose h)))
  · have : (fun x : T => (((stepStrong (P x) D (Z x) R' bs).T c' : unitaryGroup (Config L) ℂ) : Op L)) =
        fun _ => (1 : Op L) := funext fun x => by
      simp only [stepStrong, dite_eq_right h]; rfl
    rw [this]
    exact emeas_const _

theorem emeas_Tall (hT : TsumStmt) (hBO : BirthOpStmt L) (hrq : RqVar P₀ P) (hD : DBorel D)
    (p : Pres T Z) :
    EMeas fun x : T => (((stepStrong (P x) D (Z x) R' bs).Tall : unitaryGroup (Config L) ℂ) : Op L) := by
  have : ∀ x : T, (stepStrong (P x) D (Z x) R' bs).Tall =
      ((List.finRange (sPart L R').n).map fun c => (stepStrong (P x) D (Z x) R' bs).T c).prod :=
    fun x => by
      unfold StrongData.Tall BHComponents.gates
      simp [PX.Partition.parts, List.ofFn_eq_map]
      rfl
  simp only [this]
  exact emeas_unitary_prod (List.finRange (sPart L R').n)
    (fun c (x : T) => (stepStrong (P x) D (Z x) R' bs).T c)
    fun c _ => emeas_T hT hBO hrq hD p c

theorem emeas_congr {ι κ : Type*} {K K' : Ω → Matrix ι κ ℂ} (h : ∀ x, K x = K' x)
    (hK : EMeas K') : EMeas K := by
  have : K = K' := funext h
  rw [this]; exact hK

theorem measurable_congr' {β : Type*} [MeasurableSpace β] {f g : Ω → β} (h : ∀ x, f x = g x)
    (hg : Measurable g) : Measurable f := by
  have : f = g := funext h
  rw [this]; exact hg

theorem measurable_norm_of_emeas {K : Ω → Op L} (h : EMeas K) : Measurable fun ω => ‖K ω‖ := by
  have hK : Measurable K := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j
  exact continuous_norm.measurable.comp hK

def step_pres (hT : TsumStmt) (hBO : BirthOpStmt L) (hrq : RqVar P₀ P) (hD : DBorel D)
    (p : Pres T Z) :
    Pres T fun x => (stepData (P x) D (Z x) R' bs).out := by
  have hm : ∀ x : T, SameMeta P₀ (P x) := fun x => by
    rw [← hrq x]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hex : ∀ x : T, ∃ f : RIso (stepData P₀ D p.Y₀ R' bs).out (stepData (P x) D (Z x) R' bs).out,
      Ren P₀ (P x) D bs R' (p.e x).ea (p.e x).eo (p.e x).ep f :=
    fun x => step_iso P₀ (P x) D bs R' (p.e x) (hm x)
  choose f hf using hex
  have hcO := p.cO
  have hcP := p.cP
  haveI hcI : Countable p.Y₀.inter.st.pend.idx := hcP
  have hTall := emeas_Tall (R' := R') (bs := bs) hT hBO hrq hD p
  -- raw budgets
  have hraw : ∀ j : p.Y₀.st.aIdx, Measurable fun x : T => ((Z x).st.atom ((p.e x).ea j)).raw := by
    intro j
    by_cases hk : ∃ K ρ, (p.Y₀.st.atom j).kind = .table K ρ
    · have : (fun x : T => ((Z x).st.atom ((p.e x).ea j)).raw) =
          fun x : T => kρ ((Z x).st.atom ((p.e x).ea j)).kind :=
        funext fun x => (raw_eq _ _ ((hf x).2.2.2.1 j)).1 hk
      rw [this]; exact p.rho j
    · have : (fun x : T => ((Z x).st.atom ((p.e x).ea j)).raw) =
          fun x : T => ‖((Z x).st.atom ((p.e x).ea j)).op‖ :=
        funext fun x => (raw_eq _ _ ((hf x).2.2.2.1 j)).2 hk
      rw [this]; exact measurable_norm_of_emeas (p.atom j)
  have hEL := fun x : T => (hf x).2.2.2.2.1
  have hER := fun x : T => (hf x).2.2.2.2.2.1
  have hOL := fun x : T => (hf x).2.2.2.2.2.2.1
  have hOR := fun x : T => (hf x).2.2.2.2.2.2.2.1
  have hP := fun x : T => (hf x).2.2.2.2.2.2.2.2
  have atomF : ∀ j : {j // (stepData P₀ D p.Y₀ R' bs).asgA j = none} ⊕ TIx L bs,
      EMeas fun x : T => (((stepData (P x) D (Z x) R' bs).out.st.atom ((f x).ea j)).op) := by
    rintro (⟨j, h⟩ | τ)
    · refine emeas_congr (fun x => ?_) (p.atom j)
      obtain ⟨h', hh⟩ := hEL x j h
      exact (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.aIdx =>
        ((stepData (P x) D (Z x) R' bs).out.st.atom a).op) hh).trans (out_atom_inl_op _ _)
    · have hm' : EMeas fun x : T => (((stepStrong (P x) D (Z x) R' bs).Tall : Op L) *
            ((∑ j ∈ Finset.univ.filter (fun j => (stepData P₀ D p.Y₀ R' bs).asgA j = some τ),
              ((Z x).st.atom ((p.e x).ea j)).op) +
            ∑' q, if (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ then
              ((Z x).st.pend.entry ((p.e x).ep q)).op else 0) *
            star ((stepStrong (P x) D (Z x) R' bs).Tall : Op L)) := by
        refine (hTall.mul (EMeas.add (emeas_finset_sum _ fun j _ => p.atom j) ?_)).mul hTall.star
        refine hT.1 (fun q (x : T) => if (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ then
          ((Z x).st.pend.entry ((p.e x).ep q)).op else 0) fun q => ?_
        by_cases hq : (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ
        · exact emeas_congr (fun x => ite_eq_left hq) (p.pend q)
        · exact emeas_congr (fun x => ite_eq_right hq) (emeas_const _)
      refine emeas_congr (fun x => ?_) hm'
      refine (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.aIdx =>
        ((stepData (P x) D (Z x) R' bs).out.st.atom a).op) (hER x τ)).trans ?_
      refine (out_atom_inr_op (stepData (P x) D (Z x) R' bs) τ).trans ?_
      unfold StrongData.Ftab
      rw [atab_re P₀ (P x) D bs R' (hf x) τ]
      rfl
  have rhoF : ∀ j : {j // (stepData P₀ D p.Y₀ R' bs).asgA j = none} ⊕ TIx L bs,
      Measurable fun x : T => kρ ((stepData (P x) D (Z x) R' bs).out.st.atom ((f x).ea j)).kind := by
    rintro (⟨j, h⟩ | τ)
    · refine measurable_congr' (fun x => ?_) (p.rho j)
      obtain ⟨h', hh⟩ := hEL x j h
      exact (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.aIdx =>
        kρ ((stepData (P x) D (Z x) R' bs).out.st.atom a).kind) hh).trans (out_atom_inl_kρ _ _)
    · have hm' : Measurable fun x : T =>
          (∑ j ∈ Finset.univ.filter (fun j => (stepData P₀ D p.Y₀ R' bs).asgA j = some τ),
            ((Z x).st.atom ((p.e x).ea j)).raw) +
          ∑' q, if (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ then
            ‖((Z x).st.pend.entry ((p.e x).ep q)).op‖ else 0 := by
        refine (Finset.measurable_sum _ fun j _ => hraw j).add ?_
        refine hT.2 (fun q (x : T) => if (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ then
          ‖((Z x).st.pend.entry ((p.e x).ep q)).op‖ else 0) fun q => ?_
        by_cases hq : (stepData P₀ D p.Y₀ R' bs).asgQ q = some τ
        · exact measurable_congr' (fun x => ite_eq_left hq) (measurable_norm_of_emeas (p.pend q))
        · exact measurable_congr' (fun x => ite_eq_right hq) measurable_const
      refine measurable_congr' (fun x => ?_) hm'
      refine (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.aIdx =>
        kρ ((stepData (P x) D (Z x) R' bs).out.st.atom a).kind) (hER x τ)).trans ?_
      refine (out_atom_inr_kρ (stepData (P x) D (Z x) R' bs) τ).trans ?_
      rw [rho_re P₀ (P x) D bs R' (hf x) τ]
  have ordF : ∀ i : p.Y₀.st.ord.idx ⊕ (stepData P₀ D p.Y₀ R' bs).Rel,
      EMeas fun x : T => ((stepData (P x) D (Z x) R' bs).out.st.ord.entry ((f x).eo i)).op := by
    rintro (i | ⟨q, hq⟩)
    · refine emeas_congr (fun x => ?_) ((hTall.mul (p.ord i)).mul hTall.star)
      exact (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.ord.idx =>
        ((stepData (P x) D (Z x) R' bs).out.st.ord.entry a).op) (hOL x i)).trans
        (out_ord_inl_op _ _)
    · refine emeas_congr (fun x => ?_) ((hTall.mul (p.pend q)).mul hTall.star)
      obtain ⟨h', hh⟩ := hOR x q hq
      exact (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.ord.idx =>
        ((stepData (P x) D (Z x) R' bs).out.st.ord.entry a).op) hh).trans (out_ord_inr_op _ _)
  have pendF : ∀ q : (stepData P₀ D p.Y₀ R' bs).Stay,
      EMeas fun x : T => ((stepData (P x) D (Z x) R' bs).out.st.pend.entry ((f x).ep q)).op := by
    rintro ⟨q, hq⟩
    refine emeas_congr (fun x => ?_) ((hTall.mul (p.pend q)).mul hTall.star)
    obtain ⟨h', hh⟩ := hP x q hq
    exact (congrArg (fun a : (stepData (P x) D (Z x) R' bs).out.st.pend.idx =>
      ((stepData (P x) D (Z x) R' bs).out.st.pend.entry a).op) hh).trans (out_pend_op _ _)
  have gateF : ∀ c : Fin (sPart L R').n,
      EMeas fun x : T => (((stepData (P x) D (Z x) R' bs).out.st.gate (cellE (f x) c) :
        unitaryGroup (Config L) ℂ) : Op L) := by
    intro c
    have hm' : EMeas fun x : T => (((stepStrong (P x) D (Z x) R' bs).T c : unitaryGroup (Config L) ℂ) :
        Op L) * (((((List.finRange p.Y₀.st.part.n).filter fun c₀ =>
          p.Y₀.st.part.cell c₀ ⊆ (sPart L R').cell c).map
          fun c₀ => (Z x).st.gate (cellE (p.e x) c₀)).prod : unitaryGroup (Config L) ℂ) : Op L) :=
      (emeas_T (bs := bs) (R' := R') hT hBO hrq hD p c).mul
        (emeas_unitary_prod (((List.finRange p.Y₀.st.part.n).filter fun c₀ =>
          p.Y₀.st.part.cell c₀ ⊆ (sPart L R').cell c))
          (fun c₀ (x : T) => (Z x).st.gate (cellE (p.e x) c₀)) (fun c₀ _ => p.gate c₀))
    refine emeas_congr (fun x => ?_) hm'
    have hc : cellE (f x) c = c := Fin.ext rfl
    refine (congrArg (fun c'' : Fin (sPart L R').n =>
      ((((stepStrong (P x) D (Z x) R' bs).T c'' * (stepStrong (P x) D (Z x) R' bs).oldGates c'' :
        unitaryGroup (Config L) ℂ)) : Op L)) hc).trans ?_
    rw [Submonoid.coe_mul]
    congr 1
    exact congrArg (fun u : unitaryGroup (Config L) ℂ => (u : Op L))
      (oldGates_re (P x) D bs R' (p.e x) c)
  have hcO' : Countable (p.Y₀.st.ord.idx ⊕ (stepData P₀ D p.Y₀ R' bs).Rel) := inferInstance
  have hcP' : Countable (stepData P₀ D p.Y₀ R' bs).Stay := inferInstance
  exact ⟨(stepData P₀ D p.Y₀ R' bs).out, hcO', hcP', f, atomF, rhoF, ordF, pendF, gateF, p.U⟩

end Meas

/-- **STEP** (frozen statement `QPMR.StepStmt`). -/
theorem step (L : ℕ) : QPMR.StepStmt L := by
  intro hT hBO Ω _ T Z P₀ P D hrq hD c F bs _ p
  exact ⟨step_pres (R' := cc (commitBs c F bs)) hT hBO hrq hD p⟩

end QPMRStep
