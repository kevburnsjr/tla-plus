-------------------------------- MODULE atomic ---------------------------------

EXTENDS Integers, TLC, Sequences, FiniteSets
CONSTANTS Clients, Keys, Leases, LimitAcquire, LimitRefresh, NULL, TTL

Symmetry ==
    Permutations(Keys) \union Permutations(Leases) \union Permutations(Clients)

(*--algorithm atomic
variables
    epoch   = 0,
    key     = [k \in Keys |-> NULL],
    lease   = [l \in Leases |-> [
        acquire |-> 0,
        client  |-> NULL, 
        exp     |-> NULL, 
        keys    |-> {}, 
        locked  |-> FALSE,
        refresh |-> 0
    ]],
    change = FALSE,
    running = Clients;

define
    KeysAvailable     == {k \in Keys: key[k] = NULL}
    LeasesAcquirable  == {l \in Leases: lease[l].acquire < LimitAcquire}
    LeasesAvailable   == {l \in LeasesAcquirable: lease[l].exp = NULL}
    LeasesByClient(c) == {l \in Leases: lease[l].client = c}
    LeasesExpired     == {l \in Leases: lease[l].exp # NULL /\ lease[l].exp <= epoch}
    LeasesRefreshable == {l \in Leases: lease[l].refresh < LimitRefresh}
end define;

fair process client \in Clients
variables
    wants \in SUBSET Keys;
begin
    Client:
        either \* Lease Acquire
            if wants # {} then
                with l \in LeasesAvailable do
                    lease[l] := [
                        acquire |-> @.acquire + 1,
                        client  |-> self,
                        exp     |-> epoch + TTL,
                        refresh |-> 0
                    ] @@ lease[l];
                end with;
            end if;
        or \* Key Acquire
            with k \in wants \intersect KeysAvailable do
                with l \in LeasesByClient(self) do
                    key[k] := l;
                    lease[l] := [
                        keys |-> @.keys \union {k}
                    ] @@ lease[l];
                    wants := wants \ {k};
                end with;
            end with;
        or \* Lease Refresh
            with l \in LeasesByClient(self) \intersect LeasesRefreshable do
                lease[l] := [
                    exp     |-> epoch + TTL,
                    refresh |-> @.refresh + 1
                ] @@ lease[l];
            end with;
        or \* Lease Revoke
            if wants = {} then
                with l \in LeasesByClient(self) do
                    key := [b \in lease[l].keys |-> NULL] @@ key;
                    lease[l] := [
                        client  |-> NULL,
                        exp     |-> NULL,
                        keys    |-> {}
                    ] @@ lease[l];
                end with;
            end if;
        end either;
        if LeasesByClient(self) # {} \/ (wants # {} /\ LeasesAcquirable # {}) then
            goto Client;
        else
            running := running \ {self};
        end if;
end process;

fair process clock = "clock"
variable
    prev = NULL,
    tick = 0
begin
    Tick:
        epoch := epoch + 1;
        if LeasesExpired # {} then
            key := [k \in UNION {lease[l].keys: l \in LeasesExpired} |-> NULL] @@ key;
            lease := [l \in LeasesExpired |-> [
                client  |-> NULL,
                exp     |-> NULL,
                keys    |-> {}
            ] @@ lease[l]] @@ lease;
        end if;
        if prev # lease then
            prev := lease;
            tick := 0;
        else
            tick := tick +1;
        end if;
        await tick < TTL \/ lease # prev \/ running = {};
        if running # {} then
            goto Tick;
        end if;
end process;

end algorithm;*)
\* BEGIN TRANSLATION (chksum(pcal) = "e9d07267" /\ chksum(tla) = "bfac3d3d")
VARIABLES pc, epoch, key, lease, change, running

(* define statement *)
KeysAvailable == {k \in Keys: key[k] = NULL}
LeasesAcquirable == {l \in Leases: lease[l].acquire < LimitAcquire}
LeasesAvailable == {l \in LeasesAcquirable: lease[l].exp = NULL}
LeasesByClient(c) == {l \in Leases: lease[l].client = c}
LeasesExpired == {l \in Leases: lease[l].exp /= NULL /\ lease[l].exp <= epoch}
LeasesRefreshable == {l \in Leases: lease[l].refresh < LimitRefresh}

VARIABLES wants, prev, tick

vars == << pc, epoch, key, lease, change, running, wants, prev, tick >>

ProcSet == (Clients) \union {"clock"}

Init == (* Global variables *)
    /\ epoch = 0
    /\ key = [k \in Keys |-> NULL]
    /\ lease = [l \in Leases |-> [
            acquire |-> 0,
            client |-> NULL,
            exp |-> NULL,
            keys |-> {},
            locked |-> FALSE,
            refresh |-> 0
        ]]
    /\ change = FALSE
    /\ running = Clients
    (* Process client *)
    /\ wants \in [Clients -> SUBSET Keys]
    (* Process clock *)
    /\ prev = NULL
    /\ tick = 0
    /\ pc = [self \in ProcSet |-> CASE self \in Clients -> "Client"
        [] self = "clock" -> "Tick"]

Client(self) ==
    /\ pc[self] = "Client"
    /\
        \/
            /\ IF wants[self] /= {}
                THEN
                    /\ \E l \in LeasesAvailable:
                        lease' = [lease EXCEPT ![l] = [
                                acquire |-> @.acquire + 1,
                                client |-> self,
                                exp |-> epoch + TTL,
                                refresh |-> 0
                            ] @@ lease[l]]
                ELSE
                    /\ TRUE
                    /\ lease' = lease
            /\ UNCHANGED << key, wants >>
        \/
                /\ \E k \in wants[self] \intersect KeysAvailable:
                    \E l \in LeasesByClient(self):
                        /\ key' = [key EXCEPT ![k] = l]
                        /\ lease' = [lease EXCEPT ![l] = [
                                keys |-> @.keys \union {k}
                            ] @@ lease[l]]
                        /\ wants' = [wants EXCEPT ![self] = wants[self] \ {k}]
        \/
                /\ \E l \in LeasesByClient(self) \intersect LeasesRefreshable:
                    lease' = [lease EXCEPT ![l] = [
                            exp |-> epoch + TTL,
                            refresh |-> @.refresh + 1
                        ] @@ lease[l]]
                /\ UNCHANGED << key, wants >>
        \/
                /\ IF wants[self] = {}
                    THEN
                        /\ \E l \in LeasesByClient(self):
                            /\ key' = [b \in lease[l].keys |-> NULL] @@ key
                            /\ lease' = [lease EXCEPT ![l] = [
                                    client |-> NULL,
                                    exp |-> NULL,
                                    keys |-> {}
                                ] @@ lease[l]]
                    ELSE
                        /\ TRUE
                        /\ UNCHANGED << key, lease >>
                /\ wants' = wants
    /\ IF LeasesByClient(self) /= {} \/ (wants' [self] /= {} /\ LeasesAcquirable /= {})
        THEN
            /\ pc' = [pc EXCEPT ![self] = "Client"]
            /\ UNCHANGED running
        ELSE
            /\ running' = running \ {self}
            /\ pc' = [pc EXCEPT ![self] = "Done"]
    /\ UNCHANGED << epoch, change, prev, tick >>

client(self) == Client(self)

Tick ==
    /\ pc["clock"] = "Tick"
    /\ epoch' = epoch + 1
    /\ IF LeasesExpired /= {}
        THEN
            /\ key' = [k \in UNION {lease[l].keys: l \in LeasesExpired} |-> NULL] @@ key
            /\ lease' = [l \in LeasesExpired |-> [
                    client |-> NULL,
                    exp |-> NULL,
                    keys |-> {}
                ] @@ lease[l]] @@ lease
        ELSE
            /\ TRUE
            /\ UNCHANGED << key, lease >>
    /\ IF prev /= lease'
        THEN
            /\ prev' = lease'
            /\ tick' = 0
        ELSE
            /\ tick' = tick + 1
            /\ prev' = prev
    /\ tick' < TTL \/ lease' /= prev' \/ running = {}
    /\ IF running /= {}
        THEN
            /\ pc' = [pc EXCEPT !["clock"] = "Tick"]
        ELSE
            /\ pc' = [pc EXCEPT !["clock"] = "Done"]
    /\ UNCHANGED << change, running, wants >>

clock == Tick

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating ==
    /\ \A self \in ProcSet: pc[self] = "Done"
    /\ UNCHANGED vars

Next == clock
\/ (\E self \in Clients: client(self))
\/ Terminating

Spec ==
    /\ Init /\ [][Next]_vars
    /\ \A self \in Clients: WF_vars(client(self))
    /\ WF_vars(clock)

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION
LeasesAlwaysExpireEventually == []<>(\A l \in Leases: lease[l].exp = NULL)
KeysAlwaysExpireEventually == []<>(\A k \in Keys: key[k] = NULL)

================================================================================