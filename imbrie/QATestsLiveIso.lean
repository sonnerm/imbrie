import imbrie.QUSurOne

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

theorem route_roster_iso {P : PX.Params} {Z Z' : GState L} (e : I1QRel.RIso Z Z')
    (hr : GF.Roster P Z) : GF.Roster P Z' := by
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, -, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Z) (W' := W') e
  have hI (q) : (W'.gs.ori (x.ep q)).I = (Z.ori q).I := by
    unfold GState.ori
    rw [x.orig, x.gI]
    rfl
  have hn (q) : (W'.gs.ori (x.ep q)).n = (Z.ori q).n := by
    unfold GState.ori
    rw [x.orig, x.gn]
    rfl
  have hp (i p y α I) (hk : (W'.gs.st.atom (x.ea i)).kind = .pos p y α I) :
      (Z.st.atom i).kind = .pos p y α I := by
    apply QUSur.eq_pos_of_eraseρ
    exact (x.akind i).symm.trans (by rw [hk]; rfl)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,QULe.pendGF_of_rIso e.symm hr.st.pendGF⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro a
    obtain ⟨i,rfl⟩ := x.eo.surjective a
    rw [x.oan,x.obk]
    exact hr.st.ordAnc i
  · intro a
    obtain ⟨i,rfl⟩ := x.eo.surjective a
    rw [x.obk]
    exact hr.st.ordBk i
  · intro a
    obtain ⟨i,rfl⟩ := x.eo.surjective a
    rw [x.obk,x.ogr]
    exact hr.st.ordJ3 i
  · intro a
    obtain ⟨i,rfl⟩ := x.eo.surjective a
    rw [x.ogr]
    exact hr.st.ordPos i
  · intro a p y α I hk
    obtain ⟨i,rfl⟩ := x.ea.surjective a
    rw [x.abook]
    exact hr.st.posBk i p y α I (hp _ _ _ _ _ hk)
  · intro a p y α I hk
    obtain ⟨i,rfl⟩ := x.ea.surjective a
    rw [x.abook]
    exact hr.st.posJ3 i p y α I (hp _ _ _ _ _ hk)
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [x.pbs]
    exact hr.st.pendBk q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hI]
    exact hr.p2.ival q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hI,x.pbs]
    exact hr.p2.sub q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hI,x.pan]
    exact hr.p2.anchor q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hn]
    exact hr.p3.npos q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hn,x.pgr]
    exact hr.p3.grade q
  · intro a
    obtain ⟨q,rfl⟩ := x.ep.surjective a
    rw [hI,hn,x.pbs,x.pgr]
    exact hr.p3.reach q

theorem route_pos_iso {Z Z' : GState L} (e : I1QRel.RIso Z Z') {c : ℕ}
    (hp : ∀ i, (Z.st.atom i).IsPos → (Z.st.atom i).book.card ≤ c) :
    ∀ i, (Z'.st.atom i).IsPos → (Z'.st.atom i).book.card ≤ c := by
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, -, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Z) (W' := W') e
  rintro a ⟨p,y,α,I,hk⟩
  obtain ⟨i,rfl⟩ := x.ea.surjective a
  rw [x.abook]
  exact hp i ⟨p,y,α,I,QUSur.eq_pos_of_eraseρ ((x.akind i).symm.trans (by rw [hk]; rfl))⟩

theorem route_beyond_iso (P : PX.Params) {Z Z' : GState L} (e : I1QRel.RIso Z Z')
    (hg : Z.st.GradedFinite) (hf : ∀ i, P.a Z.st.k ≤ (Z.st.ord.entry i).grade) :
    ∀ i ∉ Weak.sel P Z'.st, P.b Z'.st.k ≤ (Z'.st.ord.entry i).grade := by
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, -, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Z) (W' := W') e
  have hg' : W'.gs.st.GradedFinite := by
    intro p
    refine ((hg p).image x.eo).subset ?_
    intro a ha
    obtain ⟨i,rfl⟩ := x.eo.surjective a
    change (W'.gs.st.ord.entry (x.eo i)).grade = p at ha
    rw [x.ogr] at ha
    exact ⟨i,ha,rfl⟩
  intro a h
  obtain ⟨i,rfl⟩ := x.eo.surjective a
  by_contra! ht
  apply h
  rw [WeakA.mem_sel_iff P hg', Weak.selSet,Set.mem_ofPred_eq]
  exact ⟨by rw [x.ogr,x.k]; exact hf i,ht⟩

end QATests
