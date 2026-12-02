export const SAMPLES = [
  {
    id: "podcast",
    label: "podcast · en",
    text: "so welcome back to the show today i want to talk about something that's been on my mind a lot lately which is why more choice can actually make us less happy um you'd think that having more options is always better right but it turns out the opposite is often true there's this famous study where they gave shoppers either six jams to try or twenty four and the people with fewer options were way more likely to actually buy something and honestly i see this in my own life all the time like when a menu is too long i just freeze and end up ordering the same thing i always get so the takeaway for me is that constraints aren't really the enemy they're kind of freeing",
  },
  {
    id: "standup",
    label: "standup · en",
    text: "okay um so quick update from my side yesterday i i finished the export script and uh got the parity gate passing the int8 model comes in at about twenty four megabytes which um should be fine for the browser today i'm going to wire up the demo page and then uh then start on the windowing merge if if nothing blows up we sh- we should have something clickable by friday oh and one more thing the uh the tokenizer cache made cold starts a lot faster",
  },
  {
    id: "voice-memo",
    label: "voice memo · en",
    text: "okay note to self for the trip next month i really need to book the flights before the prices go up i checked yesterday and they were already creeping up so i'm thinking we fly out on the fifteenth and come back the twenty second i should also look into whether we need any vaccinations and remind myself to tell the landlord we'll be away so someone can keep an eye on the place oh and cancel the gym for that month there's no point paying for it if i'm not even in the city",
  },
  {
    id: "interview",
    label: "interview · en",
    text: "so people always ask why we run the models on the phone instead of the cloud and um honestly the answer is kind of boring it's latency and it's privacy if the model lives where the audio lives you never upload anything and you never wait on a network round trip the phone in your pocket is uh is absurdly capable most of that compute just sits idle all day when we started the the first prototype was a server model and every design review kept hitting the same wall somebody would ask what happens on the subway and we didn't have a good answer so we flipped it we said the model has to fit on the device it has to run in real time and it has to work in airplane mode and that constraint turned out to be um kind of liberating actually because once inference is free you stop rationing it you can format every transcript as it streams in nobody is metering you the tradeoff is that you have to be honest about model size we spend most of our time now on distillation and quantization trying to lose um to lose megabytes without losing accuracy it's slow careful work and uh some weeks you go backwards but when a thirty minute recording formats in a couple of seconds on a three year old phone with the radio off that's that's the whole pitch really the demo is the argument",
  },
  {
    id: "reunion",
    label: "reunión · es",
    text: "eh bueno entonces la reunión de mañana este se movió al jueves a las diez porque la sala grande estaba ocupada o sea otra vez lo siento qué más ah sí los resultados del piloto llegaron el martes y se ven bastante bien la retención subió casi un cinco por ciento este sobre todo en usuarios nuevos alguien puede avisar al equipo de madrid que necesitamos las traducciones antes del viernes gracias",
  },
];
