//
// start of math code
//

// the orders of all non-abelian simple groups of order <= 200000
// are multiples of one of the numbers in the following list.
//
// To regenerate for a different bound, in GAP:
//   simpleOrders:=[];;
//   for g in SimpleGroupsIterator(1,200000) do
//     o := Size(g);
//     if ForAll(simpleOrders, x -> o mod x <> 0) then Add(simpleOrders, o); fi;
//   od;
var simpleOrders = [ 60, 168, 1092, 2448, 5616, 6072, 25308, 29120, 32736,
39732, 51888, 74412, 150348, 194472 ];

//
function isSolvableOrder(n) {
  for (var i = 0; i < simpleOrders.length; i++) {
    if (n % simpleOrders[i] == 0) {
      return false;
    }
  }
  return true;
}

// primes up to RootInt(200000) = 447; enough to factor any n <= 200000, since a
// composite n always has a prime factor <= sqrt(n).
//
// To regenerate for a different bound, in GAP:
//   smallPrimes:=Filtered([1..RootInt(200000)], IsPrimeInt);
var smallPrimes = [ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
421, 431, 433, 439, 443 ];

// Compute factors of an integer (only valid if 1 <= n <= 200000);
// returns a list of primes. Works using recursion plus memoization.
var factorsCache = [ -1, [] ];
function factors(n) {
  if (factorsCache[n]) { return factorsCache[n]; }

  for (var i = 0; i < smallPrimes.length; i++) {
    var p = smallPrimes[i];
    // nothing above sqrt(n) can divide n unless n itself is prime, so stop
    // here rather than scanning the whole list for every prime argument
    if (p * p > n) { break; }
    if (n % p == 0) {
      factorsCache[n] = [ p ].concat(factors(n/p));
      return factorsCache[n];
    }
  }
  // must be a prime
  factorsCache[n] = [ n ];
  return factorsCache[n];
}

// GAP function Collected() in JavaScript
function collected(list) {
  var c = [];
  if (list.length == 0) { return c; }
  // Sorting a copy is what makes this general, but every caller passes a
  // factorization, which factors() already returns in ascending order --
  // and checking for that is far cheaper than copying and sorting.
  var sorted = true;
  for (var j = 1; j < list.length; j++) {
    if (list[j-1] > list[j]) { sorted = false; break; }
  }
  if (!sorted) {
    list = list.slice().sort(function (a, b) {  return a - b;  });
  }
  for (var i = 0; i < list.length; i++) {
    if (c.length == 0 || c[c.length-1][0] != list[i]) {
      c.push( [list[i], 1]);
    } else {
      c[c.length-1][1]++;
    }
  }
  return c;
}

// GAP function Unique()
function unique(arr) {
  var a = [];
  for (var i=0, l=arr.length; i<l; i++)
    if (a.indexOf(arr[i]) === -1 && arr[i] !== '')
      a.push(arr[i]);
  return a;
}

//
function multiplicities(L) {
  const counts = L.reduce((acc, n) => {
    acc[n] = (acc[n] || 0) + 1;
    return acc;
  }, {});
  return Object.values(counts);
}

// What the row filter needs to know about the prime factorization of n, beyond
// factors(n) itself. The filter looks at every order on every redraw and none
// of this depends on the filter settings, so it is computed once per order.
//
// The exponents are kept as a bit set rather than as a list: bit e of
// exponentSetCache[n] is set when some prime divides n exactly e times. That is
// all the two exponent filters need (see exponentMaskWhere), and it is one
// integer per order instead of an array -- at 200000 orders the difference is
// megabytes rather than tens of megabytes.
//
// The number of prime factors with multiplicity is just factors(n).length, so
// it needs no cache of its own.
var exponentSetCache = [];
var distinctPrimesCache = [];

function cacheOrderStats(n) {
  if (exponentSetCache[n] !== undefined) { return; }

  var mults = multiplicities(factors(n));
  var set = 0;
  for (var i = 0; i < mults.length; i++) { set |= 1 << mults[i]; }

  exponentSetCache[n] = set;
  // one multiplicity per distinct prime, so this is unique(factors(n)).length
  distinctPrimesCache[n] = mults.length;
}

// Bit mask of those exponents e that satisfy the given test, so that the
// exponent filters cost one mask test per row instead of a scan over the row's
// exponents. Each mask mirrors the comparison it replaces, which is what keeps
// the blank-field behaviour intact: a blank field parses to NaN, every
// comparison against NaN is false, and so the mask comes out empty.
//
// Looking no further than 30 is safe, since an exponent e needs an order of at
// least 2^e.
function exponentMaskWhere(test) {
  var mask = 0;
  for (var e = 1; e <= 30; e++) {
    if (test(e)) { mask |= 1 << e; }
  }
  return mask;
}

//
function factorsString(n) {
  if (n == 1) { return "1"; }
  var fac = collected(factors(n));
  var str = "";
  for (var i = 0; i < fac.length; i++) {
    var p = fac[i][0];
    var k = fac[i][1];
    if (i > 0) {
      str += " ";
    }
    if (k == 1) {
      str += p;
    } else if (k > 1) {
      str += p + "^" + k;
    }
  }
  return str;  
}

//
function numberOfNilpotents(n) {
  var fac = collected(factors(n));
  var count = 1;
  for (var i = 0; i < fac.length; i++) {
    var p = fac[i][0];
    var k = fac[i][1];
    switch (k) {
    case 1: break;
    case 2: count *= 2; break;
    case 3: count *= 5; break;
    case 4: count *= (p == 2) ? 14 : 15; break;
    default:
      // Numbers of groups of order p^k for k >= 5, as far as they are known;
      // orders with an unknown prime power factor are left blank.
      //
      // Most of these are in the SmallGroups library, and can be checked and
      // extended for a different bound with, in GAP:
      //   for p in Filtered([2..20], IsPrimeInt) do
      //     k := 5;
      //     while p^k <= 200000 do
      //       if SmallGroupsAvailable(p^k) then
      //         Print(p, "^", k, " = ", NrSmallGroups(p^k), "\n");
      //       fi;
      //       k := k + 1;
      //     od;
      //   od;
      // The exceptions are 2^10, 3^8 and 3^9, which the library does not have
      // and which are taken from the literature cited on the page. Beyond
      // those -- 2^11 and up, 3^10 and up -- the numbers are not known.
      if (p == 2 && k <= 10) { count *= [51, 267, 2328, 56092, 10494213, 49487367289][k-5]; }
      else if (p == 3 && k <= 9) { count *= [67, 504, 9310, 1396077, 5937876645][k-5]; }
      else if (p == 5 && k <= 7) { count *= [77, 684, 34297][k-5]; }
      else if (p == 7 && k <= 6) { count *= [83, 860][k-5]; }
      else if (p == 11 && k == 5) { count *= 87; }
      else { return ""; } // unknown
    }
  }
  return count;
}


//
// end of math code
//

var minRange = document.getElementById('order_min');
var maxRange = document.getElementById('order_max');
var minNumPrim = document.getElementById('numprim_min');
var maxNumPrim = document.getElementById('numprim_max');
var minDistPrim = document.getElementById('distprim_min');
var maxDistPrim = document.getElementById('distprim_max');
var minPrimExpAll = document.getElementById('allprimexp_min');
var maxPrimExpAll = document.getElementById('allprimexp_max');
var minPrimExpOne = document.getElementById('oneprimexp_min');
var maxPrimExpOne = document.getElementById('oneprimexp_max');
var divisor = document.getElementById('divisor');
var anti_divisor = document.getElementById('anti_divisor');
var minTotalClasses = document.getElementById('total_min');
var maxTotalClasses = document.getElementById('total_max');
var minSolvClasses = document.getElementById('solvable_min');
var maxSolvClasses = document.getElementById('solvable_max');
var minNonsolvClasses = document.getElementById('non_solvable_min');
var maxNonsolvClasses = document.getElementById('non_solvable_max');

var defaultFilterState = {
    order_min: 1,
    order_max: 50000,
    numprim_min: 0,
    numprim_max: 15,
    distprim_min: 0,
    distprim_max: 15,
    allprimexp_min: 1,
    allprimexp_max: 15,
    oneprimexp_min: 0,
    oneprimexp_max: 15,
    divisor: 1,
    anti_divisor: "",
    
    total_other: true,
    solv_other: true,
    non_solv_other: true,
};

// TODO: use defaultFilterState to init filterState; or even merge the two?
var filterState = {};
var g_divisor = 1;
var g_anti_divisor = [];
// exponent filters, precomputed as bit masks; see exponentMaskWhere()
var g_exponentBelowMin = 0;
var g_exponentAboveMax = 0;
var g_exponentInRange = 0;


//
function getURLParameters() {
  var url = decodeURIComponent(window.location.search.substring(1));
  var params = url.split('&');

  for (var i = 0; i < params.length; i++) {
    var nameAndValue = params[i].split('=');
    var name = nameAndValue[0];
    var value = nameAndValue[1];
    var elm = document.getElementById(name);
    if (elm) {
        elm.value = value;
    }
  }
};

function setURLParameters() {
  if (history.pushState) {
    var url = window.location.origin;
    var query = [];
    for (var key in filterState) {
      var v = filterState[key];
      if (!(key in defaultFilterState) && (v == "" || v === undefined || isNaN(v))) {
        continue;
      }
      if (v != defaultFilterState[key]) {
        query.push(key+"="+v);
      }
    }
    if (query.length > 0)
      url += "?" + query.join("&");
    window.history.replaceState({path:url},'',url);
  }
};

// parse string containing a number or a power expression A^B
// and turn it into an integer. Examples:
// "2304"       -> 2304
// "3^8"        -> 6561
function parseSimplePower(expr) {
  var list = expr.split(/\^/);
  list = list.map(function(x) { return parseInt(x,10); });
  if (list.length == 1) {
      return list[0];
  } else if (list.length == 2) {
      return Math.pow(list[0], list[1]);
  }
  return 0; // TODO: signal error to user
}

// parse string containing a simple numerical expressions
// and turn it into an integer. Examples:
// "2304"       -> 2304
// "3^8"        -> 6561
// "7*3^4*37"   -> 20979
function parseSimpleProduct(expr) {
    var list = expr.split(/\s*\*\s*/);
    list = list.map(parseSimplePower);
    return list.reduce(function(x,y) { return x*y; }, 1);
}

// parse string containing a comma-separated list of simple
// numerical expressions  and turn it into a list of integers.
// Example: ""2304, 3^8, 7*3^4*37"
// is turned into [ 2304, 6561, 20979 ]
function parseSimpleExpressionList(expr) {
    var list = expr.split(/\s*,\s*/);
    return list.map(parseSimpleProduct);
}

function updateFilterState(){
    filterState['order_min'] = parseInt( minRange.value, 10 );
    filterState['order_max'] = parseInt( maxRange.value, 10 );
    filterState['numprim_min'] = parseInt( minNumPrim.value, 10 );
    filterState['numprim_max'] = parseInt( maxNumPrim.value, 10 );
    filterState['distprim_min'] = parseInt( minDistPrim.value, 10 );
    filterState['distprim_max'] = parseInt( maxDistPrim.value, 10 );
    filterState['allprimexp_min'] = parseInt( minPrimExpAll.value, 10 );
    filterState['allprimexp_max'] = parseInt( maxPrimExpAll.value, 10 );
    filterState['oneprimexp_min'] = parseInt( minPrimExpOne.value, 10 );
    filterState['oneprimexp_max'] = parseInt( maxPrimExpOne.value, 10 );
    filterState['divisor'] = divisor.value;
    filterState['anti_divisor'] = anti_divisor.value;
    g_divisor = parseSimpleProduct( divisor.value );
    g_anti_divisor = parseSimpleExpressionList( anti_divisor.value );

    // "exponent of each prime divisor is between pemin and pemax" holds unless
    // some exponent falls outside, and "exponent of at least one prime divisor
    // is between pemin1 and pemax1" holds when some exponent falls inside.
    var pemin = filterState['allprimexp_min'];
    var pemax = filterState['allprimexp_max'];
    var pemin1 = filterState['oneprimexp_min'];
    var pemax1 = filterState['oneprimexp_max'];
    g_exponentBelowMin = exponentMaskWhere(function (e) { return e < pemin; });
    g_exponentAboveMax = exponentMaskWhere(function (e) { return e > pemax; });
    g_exponentInRange = exponentMaskWhere(function (e) { return pemin1 <= e && e <= pemax1; });

    filterState['total_min'] = parseInt( minTotalClasses.value, 10 );
    filterState['total_max'] = parseInt( maxTotalClasses.value, 10 );
    filterState['solvable_min'] = parseInt( minSolvClasses.value, 10 );
    filterState['solvable_max'] = parseInt( maxSolvClasses.value, 10 );
    filterState['non_solvable_min'] = parseInt( minNonsolvClasses.value, 10 );
    filterState['non_solvable_max'] = parseInt( maxNonsolvClasses.value, 10 );
    
    var keys = ["total", "solvable", "non_solvable"];
    for (var j in keys) {
        var elems = document.getElementsByName(keys[j]);
        for (var i = 0; i < elems.length; i++){
            if (elems[i].checked){
                filterState[keys[j]] = elems[i].value;
            }
        }
    }
}

updateFilterState();

/* Custom filtering function */
DataTable.ext.search.push(
    function( settings, array_data, dataIndex, data, searchCounter ) {

        if (searchCounter == 0) {
            updateFilterState();
        }

        var div = g_divisor || 1;
        var order = parseInt( data.order, 10 ) || 0;
        if (order % div != 0) { return false; }

        var anti_div = g_anti_divisor || [];
        for (var i = 0; i < anti_div.length; ++i) {
          if (order % anti_div[i] == 0) { return false; }
        }

        var keys = ["total", "solvable", "non_solvable"];
        for (var j in keys) {
            var state = parseInt( data[keys[j]], 10 );
            if (filterState[keys[j]] == "known") {
                if (isNaN(state)) { return false; }
                var key_min = filterState[keys[j] + "_min"];
                var key_max = filterState[keys[j] + "_max"];
                if (!isNaN(key_min) && !(key_min <= state)) { return false; }
                if (!isNaN(key_max) && !(state <= key_max)) { return false; }
            }
            if (filterState[keys[j]] == "unknown" && !isNaN(state)) { return false; }
        }

        cacheOrderStats(order);

        var npmin = filterState['numprim_min'];
        var npmax = filterState['numprim_max'];
        var nprims = factors(order).length;
        if (nprims < npmin || nprims > npmax) {
            return false;
        };

        var dpmin = filterState['distprim_min'];
        var dpmax = filterState['distprim_max'];
        var dprims = distinctPrimesCache[order];
        if (dprims < dpmin || dprims > dpmax) {
            return false;
        };

        // the exponent tests, as bit masks; see exponentMaskWhere()
        var expSet = exponentSetCache[order];
        if ((expSet & g_exponentBelowMin) != 0 || (expSet & g_exponentAboveMax) != 0) {
            return false;
        };

        var pemin1 = filterState['oneprimexp_min'];
        if (!(order == 1 && pemin1 == 0) && (expSet & g_exponentInRange) == 0) {
            return false;
        };

        var min = filterState['order_min'];
        var max = filterState['order_max'];
        if ( ( isNaN( min ) && isNaN( max ) ) ||
             ( isNaN( min ) && order <= max ) ||
             ( min <= order && isNaN( max ) ) ||
             ( min <= order && order <= max ) )
        {
            return true;
        }
        return false;
    }
);

function renderTiming ( data, type, row ) {
    if (type === "display" || type === "search") {
        var rem, tmp;

        if (data == -1) {
            return "";
        }

        rem = data % 60; data = (data - rem) / 60;
        if (data < 60) {
            tmp = data + "m";
            if (rem >= 1) {
                tmp += " " + rem + "s";
            }
            return tmp;
        }

        rem = data % 60; data = (data - rem) / 60;
        if (data < 24) {
            tmp = data + "h";
            if (rem >= 1) {
                tmp += " " + rem + "m";
            }
            return tmp;
        }
        rem = data % 24; data = (data - rem) / 24;
        tmp = data + "d";
        if (rem >= 1) {
            tmp += " " + rem + "h";
        }
        return tmp;
    }
    return data;
}

// setup data table
var table = new DataTable('#group-data', {
  autoWidth: false,
  deferRender: true,
  stateSave: true,
  columns: [
    { data: "order", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "factors", type: "string" },
    { data: "total", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "nilpotent", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "solvable", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "s_not_n", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "non_solvable", type: "num", render: DataTable.render.number( ',', '.' ) },
    { data: "source_solv", type: "string" },
    { data: "time_solv", type: "num", render: renderTiming },
    { data: "source_ns", type: "string" },
    { data: "time_ns", type: "num", render: renderTiming }
  ],

  ajax: {
    url: "gap/grps.json",
    dataSrc: function ( json ) {
      for ( var i=0, ien=json.data.length ; i<ien ; i++ ) {
        var incomplete = false;

        var order = i+1;
        var facs = factorsString(order);

        var nilpotent = numberOfNilpotents(order);
        var non_solvable = json.data[i][0];
        var solvable = json.data[i][1];
        var solvNonNilpotent = "";

        if (non_solvable < 0) { non_solvable = ""; incomplete = true; }
        if (solvable < 0) {
          solvable = "";
          incomplete = true;
        } else {
          solvNonNilpotent = solvable - nilpotent;
        }
        var total = incomplete ? "" : (solvable + non_solvable);

        json.data[i] = {
              order: order,
              factors: facs,
              total: total,
              nilpotent: nilpotent,
              solvable: solvable,
              s_not_n: solvNonNilpotent,
              non_solvable: non_solvable,
              source_solv: json.data[i][3],
              time_solv: (json.data[i].length <= 5 ? -1 : json.data[i][5]),
              source_ns: json.data[i][2],
              time_ns: (json.data[i].length <= 4 ? -1 : json.data[i][4])
              };

        // determine source
        switch (json.data[i].source_ns) {
          case 0: json.data[i].source_ns = ""; break;
          case 1: json.data[i].source_ns = "SGL"; break;
          case 2: json.data[i].source_ns = "GrpConst"; break;
          case 3: json.data[i].source_ns = "Zphi"; break;
        }
        if (json.data[i].non_solvable == "0") {
            var primes = unique(factors(order));
            if (primes.length == 0) {
                json.data[i].source_ns = "trivial";
            } else if (primes.length == 1) {
                json.data[i].source_ns = "p-group";
                json.data[i].source_solv = "-";
                json.data[i].s_not_n = 0;
                json.data[i].total = nilpotent;
                json.data[i].solvable = nilpotent;
            } else if (primes.length == 2) {
                json.data[i].source_ns = "pq-group";
            } else if (order % 2 == 1) {
                json.data[i].source_ns = "odd order";
            } else if (order % 4 == 2) {
                // <https://math.stackexchange.com/questions/1270724/group-of-2n-elements-n-odd-is-not-simple>
                json.data[i].source_ns = "2*odd order";
            } else {
                json.data[i].source_ns = "PerfGrp";
                //json.data[i].source_ns = "CFSG";
            }
            json.data[i].time_ns = 0;
        }
        switch (json.data[i].source_solv) {
          case 0: json.data[i].source_solv = ""; break;
          case 1: json.data[i].source_solv = "SGL"; break;
          case 2: json.data[i].source_solv = "GrpConst"; break;
          case 3: json.data[i].source_solv = "Zphi"; break;
        }
        if (order == 2304) {
           json.data[i].source_solv = "<a href='https://doi.org/10.1016/j.jalgebra.2013.09.028'>DOI</a>"
        }
      }
      return json.data;
    }
  }
} );


// Ensure redraws are triggered when settings change

var turnOffRedraw = false;
function myRedraw(){
    if (!turnOffRedraw) {
      table.draw();
      setURLParameters();
    }
}

$(document).ready(function(){

    getURLParameters();

    // connect slider and entry fields
    minRange.addEventListener('change', myRedraw);
    maxRange.addEventListener('change', myRedraw);
    minNumPrim.addEventListener('change', myRedraw);
    maxNumPrim.addEventListener('change', myRedraw);
    minDistPrim.addEventListener('change', myRedraw);
    maxDistPrim.addEventListener('change', myRedraw);
    minPrimExpAll.addEventListener('change', myRedraw);
    maxPrimExpAll.addEventListener('change', myRedraw);
    minPrimExpOne.addEventListener('change', myRedraw);
    maxPrimExpOne.addEventListener('change', myRedraw);
    divisor.addEventListener('change', myRedraw);
    anti_divisor.addEventListener('change', myRedraw);
    minTotalClasses.addEventListener('change', myRedraw);
    maxTotalClasses.addEventListener('change', myRedraw);
    minSolvClasses.addEventListener('change', myRedraw);
    maxSolvClasses.addEventListener('change', myRedraw);
    minNonsolvClasses.addEventListener('change', myRedraw);
    maxNonsolvClasses.addEventListener('change', myRedraw);

    $('input[type=radio]').click(myRedraw);
});

function resetAll(){
    turnOffRedraw = true;
    for (var key in defaultFilterState) {
        var v = defaultFilterState[key];
        if (v === true || v === false) {
            document.getElementById(key).checked = v;
        } else {
            document.getElementById(key).value = v;
        }
    }
    updateFilterState();
    setURLParameters();
    turnOffRedraw = false;
    // Also clear DataTables' own search box: it is not part of our filter
    // options, is persisted in localStorage via stateSave, and hence survives
    // reloads -- so a forgotten search term makes the table look inexplicably
    // broken, with no hint as to why in the filter options above.
    table.search("");
    table.draw();
}
