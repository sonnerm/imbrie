import imbrie.QPMRCPassMeas

/-!
# QPMRCPass · row CPASS of package MEASRUN

`cpass L : QPMR.CPassStmt L`: the completed weak pass `FC.cpassC (P x) (Y x) (π x) (lng x)` is
piecewise presented. The pieces are the seed patterns `d = {i ∈ sel₀ | R_i ≠ 0}`; on a piece the
renaming of the pass is `QPMRCPassIso.passRIso` (no summability), the values are
`QPMRCPassMeas` (`Env`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX PX.PW PX.FC
open QPMRCPassMeas

namespace QPMRCPass

instance instCountSeedKind : Countable Weak.SeedKind := by
  refine Function.Injective.countable (f := fun k : Weak.SeedKind =>
    (match k with | .unsel => 0 | .diag => 1 | .off => 2 | .res => 3 | .long => 4 : ℕ)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

theorem cnt {L : ℕ} (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (h1 : Countable Y.st.ord.idx) (h2 : Countable Y.st.pend.idx) :
    Countable (cpassC P Y π lng).st.ord.idx ∧ Countable (cpassC P Y π lng).st.pend.idx := by
  constructor
  · show Countable ({i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st π lng)
    infer_instance
  · show Countable (((Y.st.pend.idx ⊕ NewIdx P Y.st π lng)) ⊕ ZWord P Y.st π lng)
    infer_instance

theorem smap_eq {ι ι' : Type} (f : ι → ι') (t : ShellIx ι) :
    QPMR.smap f t = I1QNat.smap f t := by
  cases t <;> rfl

theorem sameMetaM_of_rq {P₀ P : Params} (h : { P with rq := P₀.rq } = P₀) : SameMetaM P₀ P := by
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

theorem sameMetaM_trans {P₀ P P' : Params} (h : SameMetaM P₀ P) (h' : SameMetaM P₀ P') :
    SameMetaM P P' :=
  ⟨⟨h'.sm.s.trans h.sm.s.symm, h'.sm.a.trans h.sm.a.symm, h'.sm.Cph.trans h.sm.Cph.symm,
    h'.sm.Ksh.trans h.sm.Ksh.symm, h'.sm.Cres.trans h.sm.Cres.symm, h'.sm.β.trans h.sm.β.symm,
    h'.sm.kc.trans h.sm.kc.symm, h'.sm.δaux.trans h.sm.δaux.symm⟩,
    h'.eps.trans h.eps.symm, h'.bb.trans h.bb.symm⟩

theorem ofFn_pairs {m : ℕ} {A B C D : Type} (w : Fin m → A × B) (f : A → C) (g : B → D) :
    (List.ofFn fun k => (f (w k).1, g (w k).2)) = (List.ofFn w).map fun p => (f p.1, g p.2) := by
  rw [List.map_ofFn]
  rfl

theorem emeas_congr' {Ω : Type} [MeasurableSpace Ω] {ι κ : Type*} {K K' : Ω → Matrix ι κ ℂ}
    (h : ∀ x, K x = K' x) (hK : QUGaugeBorel.EMeas K') : QUGaugeBorel.EMeas K := fun i j => by
  simpa only [h] using hK i j

theorem meas_congr' {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (h : ∀ x, f x = g x)
    (hg : Measurable g) : Measurable f := by
  rwa [funext h]

theorem trans_symm_eo {L : ℕ} {A B C : GState L} (e : I1QRel.RIso A B) (e' : I1QRel.RIso A C)
    (i : A.st.ord.idx) : (e.symm.trans e').eo (e.eo i) = e'.eo i := by
  show e'.eo (e.eo.symm (e.eo i)) = _
  rw [Equiv.symm_apply_apply]

/-- **One piece**: on a set with the seed pattern fixed, the pass is presented. -/
theorem piece {L : ℕ} {Ω : Type} [MeasurableSpace Ω] {S : Set Ω} {G₀ : GState L} {P₀ : Params}
    {lng₀ : G₀.st.ord.idx → Prop} {Y : Ω → GState L} {P : Ω → Params}
    {π : ∀ x, I1WPass.Prim (Y x).st} {lng : ∀ x, (Y x).st.ord.idx → Prop}
    (hcO : Countable G₀.st.ord.idx) (hcP : Countable G₀.st.pend.idx)
    (E : Env S G₀ P₀ lng₀ (fun y => Y y) (fun y => P y) (fun y => π y) (fun y => lng y))
    (x₀ : S)
    (hpat : ∀ y : S, ∀ i ∈ Weak.sel P₀ G₀.st,
      (R (P y) (Y y).st (π y) (lng y) ((E.ex y).eo i) ≠ 0 ↔
        R (P x₀) (Y x₀).st (π x₀) (lng x₀) ((E.ex x₀).eo i) ≠ 0)) :
    Nonempty (QPMR.Pres S fun y => cpassC (P y) (Y y) (π y) (lng y)) := by
  have hm₁ : ∀ y : S, SameMetaM (P x₀) (P y) := fun y => sameMetaM_trans (E.hm x₀) (E.hm y)
  have hL₁ : ∀ y : S, I1JNat.LngAgree (P x₀) ((E.ex x₀).symm.trans (E.ex y)).eo (lng x₀) (lng y) := by
    intro y i hi
    obtain ⟨i₀, rfl⟩ := (E.ex x₀).eo.surjective i
    have hi0 : i₀ ∈ Weak.sel P₀ G₀.st := ((facts (E.ex x₀) (E.hm x₀).sm).1 i₀).1 hi
    have h1 := E.hL y i₀ hi0
    have h2 := E.hL x₀ i₀ hi0
    rw [trans_symm_eo]
    exact h1.trans h2.symm
  let E₂ := E.reframe (E.ex x₀).symm (lng x₀) hm₁ hL₁
  have hP : ∀ y : S, ∀ i ∈ Weak.sel (P x₀) (Y x₀).st,
      (R (P y) (Y y).st (π y) (lng y) ((E₂.ex y).eo i) ≠ 0 ↔
        R (P x₀) (Y x₀).st (π x₀) (lng x₀) i ≠ 0) := by
    intro y i hi
    obtain ⟨i₀, rfl⟩ := (E.ex x₀).eo.surjective i
    have hi0 : i₀ ∈ Weak.sel P₀ G₀.st := ((facts (E.ex x₀) (E.hm x₀).sm).1 i₀).1 hi
    have := hpat y i₀ hi0
    show R (P y) (Y y).st (π y) (lng y) (((E.ex x₀).symm.trans (E.ex y)).eo ((E.ex x₀).eo i₀)) ≠ 0 ↔ _
    rw [trans_symm_eo]
    exact this
  choose r hr using fun y : S => QPMRCPassIso.passRIso (E₂.ex y) (hm₁ y).sm (π x₀) (π y)
    (lng x₀) (lng y) (E₂.hL y) (hP y)
  have : Countable (Y x₀).st.ord.idx := (E.ex x₀).eo.symm.injective.countable
  have : Countable (Y x₀).st.pend.idx := (E.ex x₀).ep.symm.injective.countable
  refine ⟨{ Y₀ := cpassC (P x₀) (Y x₀) (π x₀) (lng x₀)
            cO := (cnt _ _ _ _ inferInstance inferInstance).1
            cP := (cnt _ _ _ _ inferInstance inferInstance).2
            e := r
            atom := ?_, rho := ?_, ord := ?_, pend := ?_, gate := ?_, U := ?_ }⟩
  · intro j
    rcases j with j | i
    · exact emeas_congr' (fun x => congrArg Atom.op ((hr x).1 j)) (E₂.atom j)
    · exact emeas_congr' (fun x => ((hr x).2.1 i).1) (E₂.gd i.1)
  · intro j
    rcases j with j | i
    · exact meas_congr' (fun x => by rw [(hr x).1 j]) (E₂.rho j)
    · exact meas_congr' (fun x => ((hr x).2.1 i).2) measurable_const
  · intro i
    rcases i with i | w
    · exact emeas_congr' (fun x => by rw [(hr x).2.2.1 i]) (E₂.ord i.1)
    · refine emeas_congr' (fun x => ?_) (E₂.wOpR_meas w.1.2.1.1.1.1 w.1.2.1.1.1.2 w.1.1
        (fun hk => QPMRCPassIso.mem_sel_of_valid w.1.2.1.1.2 hk)
        (List.ofFn fun k => (w.1.2.1.2 k).1))
      rw [(hr x).2.2.2.1 w, ofFn_pairs (fun k => (w.1.2.1.2 k).1) (E₂.ex x).eo
        (I1QNat.smap (E₂.ex x).ea)]
  · intro q
    rcases q with (q | n) | z
    · exact emeas_congr' (fun x => by rw [(hr x).2.2.2.2.1 q]) (E₂.pend q)
    · rcases n with i | w | w
      · exact emeas_congr' (fun x => (hr x).2.2.2.2.2.1 i) (E₂.R_meas i.1 i.2)
      · refine emeas_congr' (fun x => ?_) (E₂.wOpR_meas w.1.2.1.1.1.1 w.1.2.1.1.1.2 w.1.1
          (fun hk => QPMRCPassIso.mem_sel_of_valid w.1.2.1.1.2 hk)
          (List.ofFn fun k => (w.1.2.1.2 k).1))
        rw [(hr x).2.2.2.2.2.2.1 w, ofFn_pairs (fun k => (w.1.2.1.2 k).1) (E₂.ex x).eo
          (I1QNat.smap (E₂.ex x).ea)]
      · refine emeas_congr' (fun x => ?_) (E₂.qOpR_meas
          (fun x => ((Y x).st.pend.entry ((E₂.ex x).ep w.2.1.1)).op) (E₂.pend w.2.1.1) w.1
          (List.ofFn fun k => (w.2.1.2 k).1))
        rw [(hr x).2.2.2.2.2.2.2.1 w, ofFn_pairs (fun k => (w.2.1.2 k).1) (E₂.ex x).eo
          (I1QNat.smap (E₂.ex x).ea)]
    · refine emeas_congr' (fun x => ?_) (E₂.zOpR_meas z.2.1.1.1 z.2.1.1.2.1 z.1
        (List.ofFn fun k => (z.2.1.2 k).1))
      rw [(hr x).2.2.2.2.2.2.2.2.1 z, ofFn_pairs (fun k => (z.2.1.2 k).1) (E₂.ex x).eo
        (I1QNat.smap (E₂.ex x).ea)]
  · intro c
    exact emeas_congr' (fun x => by rw [(hr x).2.2.2.2.2.2.2.2.2 c]) (E₂.gate c)
  · exact E₂.newU_meas

/-- **CPASS.** -/
theorem cpass (L : ℕ) : QPMR.CPassStmt L := by
  intro _hT Ω _ T Y p P₀ P π lng₀ lng hRq hTm hπ hLng
  have := p.cO
  have := p.cP
  have hmM : ∀ x : T, SameMetaM P₀ (P x) := fun x => sameMetaM_of_rq (hRq x)
  let E₀ : Env T p.Y₀ P₀ lng₀ (fun x => Y x) (fun x => P x) (fun x => π x) (fun x => lng x) :=
    { ex := p.e, hm := hmM, hL := hLng, ord := p.ord, atom := p.atom, rho := p.rho,
      pend := p.pend, gate := p.gate, U := p.U, gd := hπ.1,
      A := fun i t => by simpa only [smap_eq] using hπ.2 i t }
  let Sd : Finset p.Y₀.st.ord.idx → Set T := fun d => {x | ∀ i ∈ Weak.sel P₀ p.Y₀.st,
    (R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) ≠ 0 ↔ i ∈ d)}
  have hSd : ∀ d, MeasurableSet (Sd d) := by
    intro d
    have : Sd d = ⋂ i ∈ Weak.sel P₀ p.Y₀.st, {x : T |
        (R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) ≠ 0 ↔ i ∈ d)} := by
      ext x
      simp only [Sd, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have h0 := measurableSet_emeas_zero (E₀.R_meas i hi)
    by_cases hid : i ∈ d
    · have : {x : T | (R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) ≠ 0 ↔ i ∈ d)} =
          {x : T | R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) = 0}ᶜ := by
        ext x; simp [hid]
      rw [this]; exact h0.compl
    · have : {x : T | (R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) ≠ 0 ↔ i ∈ d)} =
          {x : T | R (P x) (Y x).st (π x) (lng x) ((p.e x).eo i) = 0} := by
        ext x; simp [hid]
      rw [this]; exact h0
  let Td : Finset p.Y₀.st.ord.idx → Set Ω := fun d => {y | ∃ h : y ∈ T, (⟨y, h⟩ : T) ∈ Sd d}
  have hTdeq : ∀ d, Td d = Subtype.val '' Sd d := by
    intro d
    ext y
    simp only [Td, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h, hy⟩; exact ⟨⟨y, h⟩, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  refine ⟨Finset p.Y₀.st.ord.idx, inferInstance, Td, fun d => ?_, fun d y hy => hy.1, ?_, fun d => ?_⟩
  · rw [hTdeq]; exact hTm.subtype_image (hSd d)
  · intro y hy
    refine Set.mem_iUnion.2 ⟨(Weak.sel P₀ p.Y₀.st).filter fun i =>
      R (P y) (Y y).st (π y) (lng y) ((p.e ⟨y, hy⟩).eo i) ≠ 0, hy, ?_⟩
    intro i hi
    simp [hi]
  · by_cases hne : (Td d).Nonempty
    · obtain ⟨y₀, hy₀T, hy₀S⟩ := hne
      let x₀ : T := ⟨y₀, hy₀T⟩
      let ι : Td d → T := fun y => ⟨y.1, y.2.1⟩
      have hι : Measurable ι := measurable_subtype_coe.subtype_mk
      let E₁ := E₀.comp ι hι
      refine piece (S := Td d) (Y := Y) (P := P) (π := π) (lng := lng) inferInstance inferInstance
        E₁ ⟨y₀, ⟨hy₀T, hy₀S⟩⟩ ?_
      intro y i hi
      have h1 := y.2.2 i hi
      have h2 := hy₀S i hi
      exact h1.trans h2.symm
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact ⟨QPMR.Pres.empty p.Y₀ _⟩

end QPMRCPass
