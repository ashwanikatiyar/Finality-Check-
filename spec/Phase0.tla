---- MODULE Phase0 ----
EXTENDS Naturals

CONSTANTS Pages, Reqs, Writers, MaxOps, MaxGen
VARIABLES pstate, gen, owner, rstate, ops, nOps, late, act

vars == <<pstate, gen, owner, rstate, ops, nOps, late, act>>

OpIds == 1..MaxOps

TypeOK ==
  /\ pstate \in [Pages -> {"FREE", "ALLOCATED"}]
  /\ gen    \in [Pages -> 0..MaxGen]
  /\ owner  \in [Pages -> Reqs \cup {"none"}]
  /\ rstate \in [Reqs -> {"IDLE", "ACTIVE", "CANCELLED"}]
  /\ ops \subseteq [id : OpIds, page : Pages, gen : 1..MaxGen,
                    writer : Writers, st : {"POSTED", "DONE"}]
  /\ nOps \in 0..MaxOps
  /\ late \subseteq OpIds

Init ==
  /\ pstate = [p \in Pages |-> "FREE"]
  /\ gen    = [p \in Pages |-> 0]
  /\ owner  = [p \in Pages |-> "none"]
  /\ rstate = [r \in Reqs |-> "IDLE"]
  /\ ops = {}
  /\ nOps = 0
  /\ late = {}
  /\ act = [name |-> "Init"]

Allocate(r, p) ==
  /\ rstate[r] = "IDLE" /\ pstate[p] = "FREE" /\ gen[p] < MaxGen
  /\ pstate' = [pstate EXCEPT ![p] = "ALLOCATED"]
  /\ gen'    = [gen EXCEPT ![p] = @ + 1]
  /\ owner'  = [owner EXCEPT ![p] = r]
  /\ rstate' = [rstate EXCEPT ![r] = "ACTIVE"]
  /\ act' = [name |-> "Allocate", req |-> r, page |-> p]
  /\ UNCHANGED <<ops, nOps, late>>

Submit(w, p) ==
  /\ pstate[p] = "ALLOCATED"
  /\ rstate[owner[p]] = "ACTIVE"
  /\ nOps < MaxOps
  /\ ops' = ops \cup {[id |-> nOps + 1, page |-> p, gen |-> gen[p],
                       writer |-> w, st |-> "POSTED"]}
  /\ nOps' = nOps + 1
  /\ act' = [name |-> "Submit", writer |-> w, page |-> p, gen |-> gen[p]]
  /\ UNCHANGED <<pstate, gen, owner, rstate, late>>

Cancel(r) ==
  /\ rstate[r] = "ACTIVE"
  /\ rstate' = [rstate EXCEPT ![r] = "CANCELLED"]
  /\ pstate' = [p \in Pages |->
        IF owner[p] = r /\ pstate[p] = "ALLOCATED" THEN "FREE" ELSE pstate[p]]
  /\ act' = [name |-> "Cancel", req |-> r]
  /\ UNCHANGED <<gen, owner, ops, nOps, late>>

Complete(o) ==
  /\ o \in ops /\ o.st = "POSTED"
  /\ ops' = (ops \ {o}) \cup {[o EXCEPT !.st = "DONE"]}
  /\ late' = IF gen[o.page] > o.gen THEN late \cup {o.id} ELSE late
  /\ act' = [name |-> "Complete", op |-> o.id]
  /\ UNCHANGED <<pstate, gen, owner, rstate, nOps>>

Next ==
  \/ \E r \in Reqs, p \in Pages : Allocate(r, p)
  \/ \E w \in Writers, p \in Pages : Submit(w, p)
  \/ \E r \in Reqs : Cancel(r)
  \/ \E o \in ops : Complete(o)

Spec == Init /\ [][Next]_vars

R1 == late = {}
====
