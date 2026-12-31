"""Test generator constants. No dependence on fitted heads or the prior test banks."""
FRESH = [
    [
        "In the present arrangement, {x} has {y} for a {r}.",
        "The position of {r} to {x} is occupied by {y} today.",
        "As of this afternoon the {r} serving {x} is {y}.",
        "Right this minute, {y} serves in the capacity of {r} to {x}.",
        "{x} counts {y} as a {r} at present.",
        "In day to day life it is {y} who acts as {x}'s {r}.",
    ],
    [
        "Make that {y} in place of the previous {r} of {x}.",
        "A change took effect at noon and {y} took over as {r} to {x}.",
        "{x} has switched to {y} as the new {r}.",
        "From this morning forward, the successor as {x}'s {r} is {y}.",
        "In a change of personnel, {y} replaced the former {r} of {x}.",
        "The handover is complete and {x} now has {y} for a {r}.",
    ],
    [
        "The tenure of {y} as {r} to {x} concluded at dusk.",
        "{x} relieved {y} of all duties as {r}.",
        "Today brought the dismissal of {y} as {x}'s {r}.",
        "The appointment of {y} as {r} to {x} expired yesterday.",
        "{y} has relinquished the post of {r} to {x}.",
        "Effective immediately, {x} has removed {y} from the position of {r}.",
    ],
    [
        "Eliminate {y} from consideration as the present {r} of {x}.",
        "The {r} working with {x} is a person other than {y}.",
        "It would be false to identify {y} as {x}'s {r}.",
        "Of all people, {y} is certainly not the {r} of {x}.",
        "{x} has a {r}, but that individual is definitely not {y}.",
        "We can rule out {y} as the person serving as {r} to {x}.",
    ],
    [
        "Were {y} the {r} of {x}, matters would look different.",
        "Imagine for a moment that {x} has {y} as a {r}.",
        "For all we know, {y} might be acting as {x}'s {r}.",
        "Could it possibly be {y} who serves as {r} to {x}?",
        "There is some chance that {x} has {y} for a {r}.",
        "Supposing {y} were the {r} of {x}, what would change?",
    ],
    [
        "A clipping from the local paper names {y} as the {r} of {x}.",
        "The courier passed on word that {x} has {y} for a {r}.",
        "In the words of a witness, {y} is serving as {x}'s {r}.",
        "A faded inscription describes {y} as the {r} of {x}.",
        "The archivist maintains that {x} counts {y} as a {r}.",
        "According to a radio bulletin, {y} acts as {r} to {x}.",
    ],
    [
        "{x} and {y} paused at the exhibit about the duties of a {r}.",
        "A discussion of what a {r} does brought {y} and {x} together.",
        "Both {x} and {y} attended the annual workshop for a {r}.",
        "The word {r} caught the attention of {x} and {y}.",
        "Between them, {y} and {x} drafted a description of a {r}.",
        "At the seminar on finding a {r}, {x} sat beside {y}.",
    ],
]
QUESTION = "Which person serves in the capacity of the {r} of {x}?"

def prose(tok):
    # Sixteen independent scene stems, extended one BPE at a time.
    scenes = [
        "red sails", "small waves", "white birds", "green reeds",
        "blue flags", "gray clouds", "thin leaves", "old boats",
        "dark shadows", "wild flowers", "brown ducks", "pink blooms",
        "yellow lights", "long branches", "low bushes", "tall trees"
    ]
    result=[]
    for scene in scenes:
        base="Near the water the "+scene+" move"
        endings=["", "slowly","very slowly","in the wind","in the cold wind","in the cold night wind",
                 "in the cold wind at dawn","in the cold wind at first light",
                 "in the cold wind before the sun rises",
                 "in the cold wind just before the sun rises",
                 "in the cold wind just before the sun rises over water",
                 "in the cold wind just before the sun rises over the water"]
        options={}
        for start in ["", "At dawn ", "By the shore ", "Early each day ", "During the spring ", "Across the bay "]:
            for mid in ["", " gently", " back and forth", " ever so slightly", " from side to side"]:
                for end in endings:
                    for extra in ["", " by the stone wall", " by the old stone wall", " beyond the far end of the pier"]:
                        t=start+(base if not start else base.lower())+mid+(" "+end if end else "")+extra+"."
                        n=len(tok.encode(t, add_special_tokens=False).ids)
                        if 10<=n<=30:
                            options.setdefault(n,t)
                        if len(options)==21: break
                    if len(options)==21: break
                if len(options)==21: break
            if len(options)==21: break
        result.extend(options[n] for n in range(10,31))
    return result
